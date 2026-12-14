/-
  MathIR/YM/SU2GeneralLBlockAxialCoercivityBridge.lean
  ----------------------------------------------------
  Toolchain: Lean 4.32.0 + targeted Mathlib submodules (zero `sorry`, zero custom axioms).

  Constructive Yang–Mills Progress (Categories C & D — General Block Side `L` Within-Block
  Axial Coercivity & Exact Failure Thresholds as `L = ⌈ℓ/a⌉ → ∞`):
  Extends the unit-hypercube (`L = 1`) axial coercivity and small-field block Poincaré
  machinery of `SU2Hypercube4DAxialCoercivityBridge` and
  `BrascampLiebTruncatedGaussianPoincareBridge` to a general 4D lattice block
  `Box4 L = {0, ..., L}^4` (`L ≥ 2`) in temporal-axial gauge (`U_{(x, 3)} = 1`) with fixed
  coarse boundary on the top/bottom faces `x 3 = 0` and `x 3 = L`, and proves the exact
  quantitative failure/obstruction thresholds as `L → ∞`.

  What IS formally proved in this module (standard axioms `propext`, `Classical.choice`,
  `Quot.sound` only):
    1. **4D Block `Box4 L` Geometry & Exact Cardinalities:**
       - `BoxV L`, `SpatialBase L`, `IntSpatialLink L`, `VertPlaq L`, `SpatialPlaq L`.
       - Exact counts: `card_spatialBase : Fintype.card (SpatialBase L) = 3 * L * (L + 1)^2`,
         `intLinkCount_eq : intLinkCount L = 3 * L * (L + 1)^2 * (L - 1)`,
         `vertPlaqCount_eq : vertPlaqCount L = 3 * L^2 * (L + 1)^2`,
         `spatialPlaqCount_eq : spatialPlaqCount L = 3 * L^2 * (L + 1)^2`,
         and `vertPlaqCount L + spatialPlaqCount L = totalPlaqCount L = 6 * L^2 * (L + 1)^2`.
       - Temporal-axial vertical plaquette holonomy `vertPlaqHol U b j = U (b, j) * (U (b, j+1))⁻¹`
         and linearized curvature `vertLinCurv A b j = A (b, j) - A (b, j+1)`.
    2. **Dirichlet Coercivity with Bound `L² / 4` (Nonlinear `SU(2)` & Linearized):**
       - `one_dim_dirichlet_poincare_two_sided` and `one_dim_dirichlet_poincare_sharp`:
         upper bound `L² / 4` for all `L ≥ 2` via midpoint splitting.
       - `box4_global_nonlinear_coercivity_flat_bdry`: global all-field nonlinear `SU(2)`
         within-block coercivity with flat boundary `U (b, 0) = U (b, L) = 1` and constant `L² / 4`.
       - `box4_global_nonlinear_coercivity_general_bdry`: global all-field nonlinear `SU(2)`
         coercivity around arbitrary fixed coarse boundary holonomies `U_bot b`, `U_top b`,
         with the same bound `L² / 4`.
       - `box4_linearized_ym_spectral_gap`: exact linearized discrete Hodge / Yang–Mills
         spectral gap `λ_min(L) ≥ 4 / L²` on `Box4 L` (and `box4_linearized_ym_spectral_gap_with_spatial`
         including any nonnegative spatial-plaquette energy).
    3. **General-`L` Small-Field Action & Haar Jacobian Oscillation + `L`-Dependent Block Poincaré:**
       - `box4_vert_plaq_quartic_approx`: exact `O(r⁴)` quartic error on all vertical plaquettes
         (`0 ≤ ∑ (defect - (1/2) ‖F‖²) ≤ (1/2) * vertPlaqCount L * r⁴`).
       - `box4_small_field_jacobian_osc`: exact `S³` Haar log-Jacobian oscillation
         (`0 ≤ ∑ (-(1/2) log (1 - ‖A_e‖²)) ≤ intLinkCount L * r²`).
       - `boxVertHessian L` (`boxVertHessian_isHermitian`, `boxVertHessian_coercive`) and
         `box4_small_field_block_poincare_general_L` (plus `box4_small_field_block_poincare_concrete`):
         `probVariance μ f ≤ (L² / (4 * β)) * exp (osc_L L c β) * ∫ euclidGradSq f ∂μ`.
    4. **Kernel-Checked Exact Failure / Obstruction Theorems as `L → ∞`:**
       - `holley_stroock_oscillation_blowup_as_L_grows` and `holley_stroock_oscillation_blowup_log_af`:
         `osc_L L c (β L) → +∞` for any `β(L) ≤ C * L⁴` (and in particular logarithmic
         asymptotic freedom `β(L) = b₀ * log L`).
       - `eigenbasis_box_width_subgaussian_failure`:
         `r_mode L c β / sigma_max L β = 2 * c / (L * √(N L)) ≤ 2 * c / (3 * L³) → 0`.
       - `axial_chart_column_variance_obstruction`: exact 1D Dirichlet midpoint Green's function
         `midpointGreenVar L β = m * (L - m) / (L * β)` (variationally exact via the tent
         maximizer), equal to `L / (4 * β)` for even `L` and `≥ (2/9) * L / β` for all `L ≥ 2`,
         breaching the northern-hemisphere `r ≤ 1/2` chart domain whenever `L > (9/8) * β`
         (and `L > β` for even `L`).

  `what_it_does_not_establish`:
    - Classification: **Category C/D** (discharges general-`L` within-block axial coercivity,
      general-`L` small-field block Poincaré, and proves exact quantitative failure thresholds
      ruling out single-step axial Holley–Stroock as `L → ∞`).
    - Does NOT construct multiscale Balaban RG blocking across scales `L^k`, large-field
      Peierls suppression, or the continuum 4D Yang–Mills mass gap
      (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.BrascampLiebTruncatedGaussianPoincareBridge
import MathIR.YM.SU2Hypercube4DAxialCoercivityBridge

set_option maxHeartbeats 600000

open scoped BigOperators ENNReal Matrix
open MeasureTheory Set Filter Topology
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.CoarseBlockHolleyStroock
open MathIR.YM.S3PoincareTensorization
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2WilsonLatticeMeasureAndTransfer
open MathIR.YM.SU2GaugeOrbitReductionAndAxialPoincare
open MathIR.YM.BrascampLiebTruncatedGaussianPoincare
open MathIR.YM.SU2Hypercube4DAxialCoercivity

namespace MathIR.YM.SU2GeneralLBlockAxialCoercivity

-- ============================================================================
-- Part 1: 4D Block `Box4 L = {0, ..., L}^4` with Temporal-Axial Gauge
-- ============================================================================

section Box4Geometry

/-- Vertices of the 4D block `Box4 L = {0, ..., L}^4`. -/
abbrev BoxV (L : ℕ) := Fin 4 → Fin (L + 1)

/-- Base spatial link index `(s, μ)` in `{0, ..., L}^3 × Fin 3` with `(s μ).val < L`. -/
abbrev SpatialBase (L : ℕ) :=
  { p : (Fin 3 → Fin (L + 1)) × Fin 3 // (p.1 p.2).val < L }

/-- Interior spatial link index `(b, k)` where `k : Fin (L - 1)` represents
    vertical coordinate `t = k.val + 1 ∈ {1, ..., L - 1}`. -/
abbrev IntSpatialLink (L : ℕ) := SpatialBase L × Fin (L - 1)

/-- Vertical `(μ, 3)`-plaquette index `(b, j)` where `b : SpatialBase L` and `j : Fin L`. -/
abbrev VertPlaq (L : ℕ) := SpatialBase L × Fin L

/-- Spatial `(μ, ν)`-plaquette index (`μ < ν : Fin 3`) at base spatial site `s` and time `t`. -/
abbrev SpatialPlaq (L : ℕ) :=
  { p : (Fin 3 → Fin (L + 1)) × Fin 3 × Fin 3 × Fin (L + 1) //
    p.2.1 < p.2.2.1 ∧ (p.1 p.2.1).val < L ∧ (p.1 p.2.2.1).val < L }

/-- Embedding an interior vertical index `k : Fin (L - 1)` to `Fin (L + 1)` via `k ↦ k + 1`. -/
def intTimeToFin {L : ℕ} (k : Fin (L - 1)) : Fin (L + 1) :=
  ⟨k.val + 1, by omega⟩

lemma intTimeToFin_val {L : ℕ} (k : Fin (L - 1)) : (intTimeToFin k).val = k.val + 1 := rfl

lemma intTimeToFin_pos {L : ℕ} (k : Fin (L - 1)) : 0 < (intTimeToFin k).val := by
  simp [intTimeToFin]

lemma intTimeToFin_lt {L : ℕ} (k : Fin (L - 1)) : (intTimeToFin k).val < L := by
  have hk := k.isLt
  simp [intTimeToFin]
  omega

lemma intTimeToFin_injective (L : ℕ) : Function.Injective (@intTimeToFin L) := by
  intro k₁ k₂ h
  apply Fin.ext
  have := congrArg Fin.val h
  simp [intTimeToFin] at this
  exact this

/-- Explicit equivalence `SpatialBase L ≃ Fin 3 × Fin L × (Fin 2 → Fin (L + 1))`. -/
def spatialBaseEquiv (L : ℕ) :
    SpatialBase L ≃ Fin 3 × Fin L × (Fin 2 → Fin (L + 1)) where
  toFun b := (b.1.2, ⟨(b.1.1 b.1.2).val, b.2⟩, b.1.2.removeNth b.1.1)
  invFun q :=
    ⟨(q.1.insertNth q.2.1.castSucc q.2.2, q.1), by
      simp only [Fin.insertNth_apply_same, Fin.val_castSucc]
      exact q.2.1.isLt⟩
  left_inv b := by
    apply Subtype.ext
    apply Prod.ext
    · dsimp only
      have hcast : (⟨(b.1.1 b.1.2).val, b.2⟩ : Fin L).castSucc = b.1.1 b.1.2 := by
        apply Fin.ext; rfl
      rw [hcast]
      exact Fin.insertNth_self_removeNth b.1.2 b.1.1
    · rfl
  right_inv q := by
    rcases q with ⟨μ, k, u⟩
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · apply Fin.ext
        simp [Fin.insertNth_apply_same]
      · funext i
        simp [Fin.removeNth, Fin.insertNth_apply_succAbove]

/-- Exact cardinality of `SpatialBase L`: `3 * L * (L + 1)^2`. -/
theorem card_spatialBase (L : ℕ) : Fintype.card (SpatialBase L) = 3 * L * (L + 1) ^ 2 := by
  rw [Fintype.card_congr (spatialBaseEquiv L)]
  simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
    Finset.card_univ]
  ring

/-- Number of interior spatial links on `Box4 L`. -/
def intLinkCount (L : ℕ) : ℕ := Fintype.card (IntSpatialLink L)

/-- Number of real degrees of freedom `N(L) = 3 * intLinkCount L` on `Box4 L`. -/
def intLinkDof (L : ℕ) : ℕ := 3 * intLinkCount L

/-- Number of vertical `(μ, 3)`-plaquettes on `Box4 L`. -/
def vertPlaqCount (L : ℕ) : ℕ := Fintype.card (VertPlaq L)

/-- Number of spatial `(μ, ν)`-plaquettes on `Box4 L`. -/
def spatialPlaqCount (L : ℕ) : ℕ := Fintype.card (SpatialPlaq L)

/-- Total number of plaquettes (vertical + spatial) on `Box4 L`: `6 * L^2 * (L + 1)^2`. -/
def totalPlaqCount (L : ℕ) : ℕ := 6 * L ^ 2 * (L + 1) ^ 2

theorem intLinkCount_eq (L : ℕ) : intLinkCount L = 3 * L * (L + 1) ^ 2 * (L - 1) := by
  unfold intLinkCount
  rw [Fintype.card_prod, card_spatialBase, Fintype.card_fin]

theorem intLinkDof_eq (L : ℕ) : intLinkDof L = 9 * L * (L + 1) ^ 2 * (L - 1) := by
  unfold intLinkDof
  rw [intLinkCount_eq]
  ring

theorem vertPlaqCount_eq (L : ℕ) : vertPlaqCount L = 3 * L ^ 2 * (L + 1) ^ 2 := by
  unfold vertPlaqCount
  rw [Fintype.card_prod, card_spatialBase, Fintype.card_fin]
  ring

/-- Explicit equivalence for spatial plaquettes `SpatialPlaq L ≃ Fin 3 × Fin L × Fin L × Fin (L + 1) × Fin (L + 1)`.
    Maps `(μ, ν)` with `μ < ν` in `Fin 3` to the unique omitted spatial axis `ρ ∈ Fin 3`. -/
private def spatialPlaqEquiv (L : ℕ) :
    SpatialPlaq L ≃ Fin 3 × Fin L × Fin L × Fin (L + 1) × Fin (L + 1) where
  toFun p :=
    let s := p.1.1
    let μ := p.1.2.1
    let ν := p.1.2.2.1
    let t := p.1.2.2.2
    -- Index the 3 ordered pairs `(0,1) ↦ 2`, `(0,2) ↦ 1`, `(1,2) ↦ 0` by the omitted axis
    let ρ : Fin 3 :=
      if μ = 0 ∧ ν = 1 then 2
      else if μ = 0 ∧ ν = 2 then 1
      else 0
    (ρ, ⟨(s μ).val, p.2.2.1⟩, ⟨(s ν).val, p.2.2.2⟩, s ρ, t)
  invFun q :=
    let ρ := q.1
    let a := q.2.1
    let b := q.2.2.1
    let c := q.2.2.2.1
    let t := q.2.2.2.2
    if h2 : ρ = 2 then
      ⟨(![a.castSucc, b.castSucc, c], 0, 1, t),
        ⟨by dsimp only; decide, by simp [a.isLt], by simp [b.isLt]⟩⟩
    else if h1 : ρ = 1 then
      ⟨(![a.castSucc, c, b.castSucc], 0, 2, t),
        ⟨by dsimp only; decide, by simp [a.isLt], by simp [b.isLt]⟩⟩
    else
      ⟨(![c, a.castSucc, b.castSucc], 1, 2, t),
        ⟨by dsimp only; decide, by simp [a.isLt], by simp [b.isLt]⟩⟩
  left_inv p := by
    rcases p with ⟨⟨s, μ, ν, t⟩, hlt, hμ, hν⟩
    apply Subtype.ext
    fin_cases μ <;> fin_cases ν
    · exact absurd hlt (by dsimp only; decide)
    · simp; funext i; fin_cases i <;> rfl
    · simp; funext i; fin_cases i <;> rfl
    · exact absurd hlt (by dsimp only; decide)
    · exact absurd hlt (by dsimp only; decide)
    · simp; funext i; fin_cases i <;> rfl
    · exact absurd hlt (by dsimp only; decide)
    · exact absurd hlt (by dsimp only; decide)
    · exact absurd hlt (by dsimp only; decide)
  right_inv q := by
    rcases q with ⟨ρ, a, b, c, t⟩
    fin_cases ρ <;> simp

theorem spatialPlaqCount_eq (L : ℕ) : spatialPlaqCount L = 3 * L ^ 2 * (L + 1) ^ 2 := by
  unfold spatialPlaqCount
  rw [Fintype.card_congr (spatialPlaqEquiv L)]
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

theorem vert_add_spatialPlaqCount (L : ℕ) :
    vertPlaqCount L + spatialPlaqCount L = totalPlaqCount L := by
  rw [vertPlaqCount_eq, spatialPlaqCount_eq, totalPlaqCount]
  ring

/-- Exact nonlinear `SU(2)` holonomy of vertical `(μ, 3)`-plaquette `(b, j)` in
    temporal-axial gauge (`U_{(x, 3)} = 1`): `U (b, j) * (U (b, j + 1))⁻¹`. -/
def vertPlaqHol {L : ℕ} (U : SpatialBase L × Fin (L + 1) → SU2Mat)
    (b : SpatialBase L) (j : Fin L) : SU2Mat :=
  U (b, j.castSucc) * (U (b, j.succ))⁻¹

/-- Exact linearized `su(2) ≃ ℝ³` curvature of vertical `(μ, 3)`-plaquette `(b, j)` in
    temporal-axial gauge (`A_{(x, 3)} = 0`): `A (b, j) - A (b, j + 1)`. -/
def vertLinCurv {ι : Type*} {L : ℕ} (A : ι × Fin (L + 1) → (Fin 3 → ℝ))
    (b : ι) (j : Fin L) : Fin 3 → ℝ :=
  A (b, j.castSucc) - A (b, j.succ)

end Box4Geometry

-- ============================================================================
-- Part 2: `L^2 / 4` bound for 1D discrete Dirichlet coercivity
-- ============================================================================

section SharpDirichletCoercivity

/-- Elementary Cauchy–Schwarz inequality on a finite set:
    `(∑ i ∈ s, f i)^2 ≤ s.card * ∑ i ∈ s, (f i)^2`. -/
private lemma sq_sum_le_card_mul_sum_sq' {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
      intro i _
      have : ∀ j ∈ s, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 :=
        fun j _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ s, 2 * f i * ∑ j ∈ s, f j = 2 * (∑ i ∈ s, f i) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, sq]; ring
    rw [h2]
    ring
  linarith

private lemma card_filter_lt_val {L : ℕ} (t : Fin (L + 1)) :
    (Finset.univ.filter (fun j : Fin L => j.val < t.val)).card = t.val := by
  have h : Finset.univ.filter (fun j : Fin L => j.val < t.val) =
      (Finset.range t.val).attach.map
        ⟨fun k => ⟨k.1, lt_of_lt_of_le (Finset.mem_range.mp k.2) (Nat.le_of_lt_succ t.isLt)⟩,
          fun k₁ k₂ h => Subtype.ext (congrArg Fin.val h)⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach, Function.Embedding.coeFn_mk, Subtype.exists, Finset.mem_range]
    constructor
    · intro hj
      exact ⟨j.val, hj, Fin.ext rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact hk
  rw [h, Finset.card_map, Finset.card_attach, Finset.card_range]

private lemma card_filter_le_val {L : ℕ} (t : Fin (L + 1)) :
    (Finset.univ.filter (fun j : Fin L => t.val ≤ j.val)).card = L - t.val := by
  have hcompl :
      (Finset.univ.filter (fun j : Fin L => j.val < t.val)).card +
      (Finset.univ.filter (fun j : Fin L => t.val ≤ j.val)).card = L := by
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin L => j.val < t.val))
        (Finset.univ.filter (fun j : Fin L => t.val ≤ j.val)) := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2; omega
    have hunion : Finset.univ.filter (fun j : Fin L => j.val < t.val) ∪
        Finset.univ.filter (fun j : Fin L => t.val ≤ j.val) = Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  rw [card_filter_lt_val t] at hcompl
  omega

private lemma sum_Icc_nat_real (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (k : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih]
    push_cast
    ring

/-- **Two-Sided 1D Discrete Dirichlet Poincaré Lemma (`one_dim_dirichlet_poincare_two_sided`):**
    For any `L ≥ 2`, `u_bot, u_top : Fin (L + 1) → ℝ`, and `d : Fin L → ℝ` with `u_bot, u_top, d ≥ 0`:
    if `u_bot t ≤ ∑_{j < t} d j` and `u_top t ≤ ∑_{j ≥ t} d j`, then choosing `u_bot` on the
    bottom half `t ≤ L / 2` and `u_top` on the top half `t > L / 2` satisfies the bound
    `∑ t, (if t.val ≤ L / 2 then u_bot t else u_top t)^2 ≤ (L^2 / 4) * ∑ j, (d j)^2`. -/
theorem one_dim_dirichlet_poincare_two_sided {L : ℕ} (hL : 2 ≤ L)
    (u_bot u_top : Fin (L + 1) → ℝ) (d : Fin L → ℝ)
    (hub : ∀ t, 0 ≤ u_bot t) (hut : ∀ t, 0 ≤ u_top t)
    (hbot : ∀ t : Fin (L + 1), u_bot t ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < t.val), d j)
    (htop : ∀ t : Fin (L + 1), u_top t ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin L => t.val ≤ j.val), d j) :
    ∑ t : Fin (L + 1), (if t.val ≤ L / 2 then (u_bot t) ^ 2 else (u_top t) ^ 2) ≤
      ((L : ℝ) ^ 2 / 4) * ∑ j : Fin L, (d j) ^ 2 := by
  set m := L / 2 with hm_def
  have hm_pos : 1 ≤ m := by omega
  have h2m_le : 2 * m ≤ L := by omega
  have hL_le : L ≤ 2 * m + 1 := by omega
  let S_bot : Finset (Fin (L + 1)) := Finset.univ.filter (fun t => t.val ≤ m)
  let S_top : Finset (Fin (L + 1)) := Finset.univ.filter (fun t => ¬ t.val ≤ m)
  have hsplit_sum :
      ∑ t : Fin (L + 1), (if t.val ≤ m then (u_bot t) ^ 2 else (u_top t) ^ 2) =
      (∑ t ∈ S_bot, (u_bot t) ^ 2) + (∑ t ∈ S_top, (u_top t) ^ 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin (L + 1) => t.val ≤ m)]
    congr 1
    · exact Finset.sum_congr rfl fun t ht => if_pos (Finset.mem_filter.mp ht).2
    · exact Finset.sum_congr rfl fun t ht => if_neg (Finset.mem_filter.mp ht).2
  -- Bound each term in `S_bot` by Cauchy–Schwarz on `j < t`
  have hbot_term : ∀ t ∈ S_bot,
      (u_bot t) ^ 2 ≤ (t.val : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < t.val), (d j) ^ 2 := by
    intro t _
    have hsq := pow_le_pow_left₀ (hub t) (hbot t) 2
    have hcs := sq_sum_le_card_mul_sum_sq' (Finset.univ.filter (fun j : Fin L => j.val < t.val)) d
    rw [card_filter_lt_val t] at hcs
    exact hsq.trans hcs
  -- Bound each term in `S_top` by Cauchy–Schwarz on `t ≤ j`
  have htop_term : ∀ t ∈ S_top,
      (u_top t) ^ 2 ≤ ((L - t.val : ℕ) : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin L => t.val ≤ j.val), (d j) ^ 2 := by
    intro t _
    have hsq := pow_le_pow_left₀ (hut t) (htop t) 2
    have hcs := sq_sum_le_card_mul_sum_sq' (Finset.univ.filter (fun j : Fin L => t.val ≤ j.val)) d
    rw [card_filter_le_val t] at hcs
    exact hsq.trans hcs
  -- Swap sums on `S_bot`
  have hbot_swap :
      ∑ t ∈ S_bot, (t.val : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < t.val), (d j) ^ 2 =
      ∑ j : Fin L, (∑ t ∈ S_bot.filter (fun t => j.val < t.val), (t.val : ℝ)) * (d j) ^ 2 := by
    calc
      ∑ t ∈ S_bot, (t.val : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < t.val), (d j) ^ 2
          = ∑ t ∈ S_bot, ∑ j : Fin L, if j.val < t.val then (t.val : ℝ) * (d j) ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.mul_sum, Finset.sum_filter]
      _ = ∑ j : Fin L, ∑ t ∈ S_bot, if j.val < t.val then (t.val : ℝ) * (d j) ^ 2 else 0 :=
            Finset.sum_comm
      _ = ∑ j : Fin L, (∑ t ∈ S_bot.filter (fun t => j.val < t.val), (t.val : ℝ)) * (d j) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            exact (Finset.sum_filter (s := S_bot) (p := fun t => j.val < t.val) _).symm
  -- Swap sums on `S_top`
  have htop_swap :
      ∑ t ∈ S_top, ((L - t.val : ℕ) : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin L => t.val ≤ j.val), (d j) ^ 2 =
      ∑ j : Fin L, (∑ t ∈ S_top.filter (fun t => t.val ≤ j.val), ((L - t.val : ℕ) : ℝ)) * (d j) ^ 2 := by
    calc
      ∑ t ∈ S_top, ((L - t.val : ℕ) : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin L => t.val ≤ j.val), (d j) ^ 2
          = ∑ t ∈ S_top, ∑ j : Fin L, if t.val ≤ j.val then ((L - t.val : ℕ) : ℝ) * (d j) ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.mul_sum, Finset.sum_filter]
      _ = ∑ j : Fin L, ∑ t ∈ S_top, if t.val ≤ j.val then ((L - t.val : ℕ) : ℝ) * (d j) ^ 2 else 0 :=
            Finset.sum_comm
      _ = ∑ j : Fin L, (∑ t ∈ S_top.filter (fun t => t.val ≤ j.val), ((L - t.val : ℕ) : ℝ)) * (d j) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            exact (Finset.sum_filter (s := S_top) (p := fun t => t.val ≤ j.val) _).symm
  -- Key arithmetic bound: `m * (m + 1) / 2 ≤ L^2 / 4`
  have hm_sq : (m : ℝ) * ((m : ℝ) + 1) / 2 ≤ (L : ℝ) ^ 2 / 4 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    have h2m : 2 * (m : ℝ) ≤ (L : ℝ) := by exact_mod_cast h2m_le
    nlinarith
  -- Per-edge combined coefficient bound
  have hcoeff : ∀ j : Fin L,
      (∑ t ∈ S_bot.filter (fun t => j.val < t.val), (t.val : ℝ)) +
      (∑ t ∈ S_top.filter (fun t => t.val ≤ j.val), ((L - t.val : ℕ) : ℝ)) ≤
      (L : ℝ) ^ 2 / 4 := by
    intro j
    by_cases hjm : j.val < m
    · -- Top half is empty since `t ∈ S_top` has `m < t.val`
      have htop_empty : S_top.filter (fun t => t.val ≤ j.val) = ∅ := by
        ext t
        simp only [S_top, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        omega
      rw [htop_empty, Finset.sum_empty, add_zero]
      -- Image of `t ↦ t.val` lies in `Icc 1 m`
      have hle_Icc : ∑ t ∈ S_bot.filter (fun t => j.val < t.val), (t.val : ℝ) ≤
          ∑ k ∈ Finset.Icc 1 m, (k : ℝ) := by
        have hmap : (S_bot.filter (fun t => j.val < t.val)).image Fin.val ⊆ Finset.Icc 1 m := by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩
          have ht' := Finset.mem_filter.mp ht
          have htm := (Finset.mem_filter.mp ht'.1).2
          exact Finset.mem_Icc.mpr ⟨by omega, htm⟩
        calc
          ∑ t ∈ S_bot.filter (fun t => j.val < t.val), (t.val : ℝ)
              = ∑ k ∈ (S_bot.filter (fun t => j.val < t.val)).image Fin.val, (k : ℝ) := by
                rw [Finset.sum_image (fun a _ b _ hab => Fin.ext hab)]
          _ ≤ ∑ k ∈ Finset.Icc 1 m, (k : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hmap fun _ _ _ => Nat.cast_nonneg _
      rw [sum_Icc_nat_real] at hle_Icc
      exact hle_Icc.trans hm_sq
    · -- Bottom half is empty since `t ∈ S_bot` has `t.val ≤ m ≤ j.val`
      have hbot_empty : S_bot.filter (fun t => j.val < t.val) = ∅ := by
        ext t
        simp only [S_bot, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        omega
      rw [hbot_empty, Finset.sum_empty, zero_add]
      -- Image of `t ↦ L - t.val` lies in `Icc 1 m`
      have hle_Icc : ∑ t ∈ S_top.filter (fun t => t.val ≤ j.val), ((L - t.val : ℕ) : ℝ) ≤
          ∑ k ∈ Finset.Icc 1 m, (k : ℝ) := by
        have hinj : Set.InjOn (fun t : Fin (L + 1) => L - t.val)
            (S_top.filter (fun t => t.val ≤ j.val) : Set (Fin (L + 1))) := by
          intro a _ b _ hab
          dsimp only at hab
          apply Fin.ext
          have ha := a.isLt
          have hb := b.isLt
          omega
        have hmap : (S_top.filter (fun t => t.val ≤ j.val)).image (fun t => L - t.val) ⊆
            Finset.Icc 1 m := by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩
          have ht' := Finset.mem_filter.mp ht
          have htm := (Finset.mem_filter.mp ht'.1).2
          have hjlt := j.isLt
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        calc
          ∑ t ∈ S_top.filter (fun t => t.val ≤ j.val), ((L - t.val : ℕ) : ℝ)
              = ∑ k ∈ (S_top.filter (fun t => t.val ≤ j.val)).image (fun t => L - t.val), (k : ℝ) := by
                rw [Finset.sum_image hinj]
          _ ≤ ∑ k ∈ Finset.Icc 1 m, (k : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hmap fun _ _ _ => Nat.cast_nonneg _
      rw [sum_Icc_nat_real] at hle_Icc
      exact hle_Icc.trans hm_sq
  rw [hsplit_sum]
  calc
    (∑ t ∈ S_bot, (u_bot t) ^ 2) + (∑ t ∈ S_top, (u_top t) ^ 2)
        ≤ (∑ t ∈ S_bot, (t.val : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < t.val), (d j) ^ 2) +
          (∑ t ∈ S_top, ((L - t.val : ℕ) : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin L => t.val ≤ j.val), (d j) ^ 2) :=
          add_le_add (Finset.sum_le_sum hbot_term) (Finset.sum_le_sum htop_term)
    _ = ∑ j : Fin L,
          ((∑ t ∈ S_bot.filter (fun t => j.val < t.val), (t.val : ℝ)) +
           (∑ t ∈ S_top.filter (fun t => t.val ≤ j.val), ((L - t.val : ℕ) : ℝ))) * (d j) ^ 2 := by
          rw [hbot_swap, htop_swap, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j : Fin L, ((L : ℝ) ^ 2 / 4) * (d j) ^ 2 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcoeff j) (sq_nonneg _)
    _ = ((L : ℝ) ^ 2 / 4) * ∑ j : Fin L, (d j) ^ 2 := by
          rw [← Finset.mul_sum]

/-- **1D Discrete Dirichlet Poincaré Inequality (`one_dim_dirichlet_poincare_sharp`):**
    For any `L ≥ 2`, nonnegative `u : Fin (L + 1) → ℝ`, and `d : Fin L → ℝ` satisfying both
    bottom telescoping `u t ≤ ∑_{j < t} d j` and top telescoping `u t ≤ ∑_{j ≥ t} d j`:
    `∑ t : Fin (L + 1), (u t)^2 ≤ (L^2 / 4) * ∑ j : Fin L, (d j)^2`. -/
theorem one_dim_dirichlet_poincare_sharp {L : ℕ} (hL : 2 ≤ L)
    (u : Fin (L + 1) → ℝ) (d : Fin L → ℝ)
    (hu : ∀ t, 0 ≤ u t)
    (hbot : ∀ t : Fin (L + 1), u t ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < t.val), d j)
    (htop : ∀ t : Fin (L + 1), u t ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin L => t.val ≤ j.val), d j) :
    ∑ t : Fin (L + 1), (u t) ^ 2 ≤ ((L : ℝ) ^ 2 / 4) * ∑ j : Fin L, (d j) ^ 2 := by
  have h := one_dim_dirichlet_poincare_two_sided hL u u d hu hu hbot htop
  simpa only [ite_self] using h

-- 1D `SU(2)` chordal-defect telescoping along a vertical column
private lemma su2_column_telescope_bot {L : ℕ} (V : Fin (L + 1) → SU2Mat) :
    ∀ t : Fin (L + 1),
      Real.sqrt (su2Defect (V t * (V 0)⁻¹)) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < t.val),
          Real.sqrt (su2Defect (V j.castSucc * (V j.succ)⁻¹)) := by
  intro ⟨k, hk⟩
  induction k with
  | zero =>
    have h0 : (⟨0, hk⟩ : Fin (L + 1)) = 0 := rfl
    rw [h0, mul_inv_cancel, su2Defect_one, Real.sqrt_zero]
    exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  | succ k ih =>
    have hkL : k < L := Nat.lt_of_succ_lt_succ hk
    have hk_succ : k < L + 1 := Nat.lt_trans hkL (Nat.lt_succ_self L)
    let j₀ : Fin L := ⟨k, hkL⟩
    have hmul : V ⟨k + 1, hk⟩ * (V 0)⁻¹ =
        (V j₀.castSucc * (V j₀.succ)⁻¹)⁻¹ * (V ⟨k, hk_succ⟩ * (V 0)⁻¹) := by
      have h1 : j₀.castSucc = ⟨k, hk_succ⟩ := rfl
      have h2 : j₀.succ = ⟨k + 1, hk⟩ := rfl
      rw [h1, h2, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
    have htri : Real.sqrt (su2Defect (V ⟨k + 1, hk⟩ * (V 0)⁻¹)) ≤
        Real.sqrt (su2Defect (V j₀.castSucc * (V j₀.succ)⁻¹)) +
        Real.sqrt (su2Defect (V ⟨k, hk_succ⟩ * (V 0)⁻¹)) := by
      rw [hmul]
      have h := sqrt_su2Defect_mul_le (V j₀.castSucc * (V j₀.succ)⁻¹)⁻¹ (V ⟨k, hk_succ⟩ * (V 0)⁻¹)
      rwa [su2Defect_inv] at h
    have hfilter :
        Finset.univ.filter (fun j : Fin L => j.val < k + 1) =
        insert j₀ (Finset.univ.filter (fun j : Fin L => j.val < k)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, j₀]
      omega
    have hj₀_not : j₀ ∉ Finset.univ.filter (fun j : Fin L => j.val < k) := by
      simp [j₀]
    rw [hfilter, Finset.sum_insert hj₀_not]
    linarith [ih hk_succ]

private lemma su2_column_telescope_top {L : ℕ} (V : Fin (L + 1) → SU2Mat) :
    ∀ t : Fin (L + 1),
      Real.sqrt (su2Defect (V t * (V ⟨L, Nat.lt_succ_self L⟩)⁻¹)) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin L => t.val ≤ j.val),
          Real.sqrt (su2Defect (V j.castSucc * (V j.succ)⁻¹)) := by
  intro t
  -- Induct on `d = L - t.val`
  suffices h : ∀ d : ℕ, ∀ t : Fin (L + 1), L - t.val = d →
      Real.sqrt (su2Defect (V t * (V ⟨L, Nat.lt_succ_self L⟩)⁻¹)) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin L => t.val ≤ j.val),
          Real.sqrt (su2Defect (V j.castSucc * (V j.succ)⁻¹)) from h (L - t.val) t rfl
  intro d
  induction d with
  | zero =>
    intro t ht
    have htL : t = ⟨L, Nat.lt_succ_self L⟩ := by
      apply Fin.ext; dsimp only; have := t.isLt; omega
    rw [htL, mul_inv_cancel, su2Defect_one, Real.sqrt_zero]
    exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  | succ d ih =>
    intro t ht
    have htlt : t.val < L := by have := t.isLt; omega
    let j₀ : Fin L := ⟨t.val, htlt⟩
    let t' : Fin (L + 1) := j₀.succ
    have hmul : V t * (V ⟨L, Nat.lt_succ_self L⟩)⁻¹ =
        (V j₀.castSucc * (V j₀.succ)⁻¹) * (V t' * (V ⟨L, Nat.lt_succ_self L⟩)⁻¹) := by
      have h1 : j₀.castSucc = t := Fin.ext rfl
      rw [h1, mul_assoc, inv_mul_cancel_left]
    have htri : Real.sqrt (su2Defect (V t * (V ⟨L, Nat.lt_succ_self L⟩)⁻¹)) ≤
        Real.sqrt (su2Defect (V j₀.castSucc * (V j₀.succ)⁻¹)) +
        Real.sqrt (su2Defect (V t' * (V ⟨L, Nat.lt_succ_self L⟩)⁻¹)) := by
      rw [hmul]
      exact sqrt_su2Defect_mul_le _ _
    have hfilter :
        Finset.univ.filter (fun j : Fin L => t.val ≤ j.val) =
        insert j₀ (Finset.univ.filter (fun j : Fin L => t'.val ≤ j.val)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
        j₀, t', Fin.val_succ]
      omega
    have hj₀_not : j₀ ∉ Finset.univ.filter (fun j : Fin L => t'.val ≤ j.val) := by
      simp [j₀, t']
    rw [hfilter, Finset.sum_insert hj₀_not]
    have ht'd : L - t'.val = d := by simp [t', j₀]; omega
    linarith [ih t' ht'd]

/-- **Global All-Field Nonlinear `SU(2)` Within-Block Coercivity with Arbitrary Fixed Coarse Boundary
    (`box4_global_nonlinear_coercivity_general_bdry`):**
    For any `L ≥ 2` and ANY `U : SpatialBase L × Fin (L + 1) → SU2Mat` (ALL-FIELD, no small-field
    assumption), comparing `U (b, t)` against the bottom coarse boundary `U (b, 0)` on `t ≤ L / 2`
    and the top coarse boundary `U (b, L)` on `t > L / 2` satisfies the `L² / 4` coercivity bound:
    `∑ b, ∑ t, (if t.val ≤ L/2 then su2Defect (U(b,t) * U(b,0)⁻¹) else su2Defect (U(b,t) * U(b,L)⁻¹))`
    `  ≤ (L^2 / 4) * ∑ b, ∑ j, su2Defect (vertPlaqHol U b j)`. -/
theorem box4_global_nonlinear_coercivity_general_bdry {L : ℕ} (hL : 2 ≤ L)
    (U : SpatialBase L × Fin (L + 1) → SU2Mat) :
    ∑ b : SpatialBase L, ∑ t : Fin (L + 1),
        (if t.val ≤ L / 2 then su2Defect (U (b, t) * (U (b, 0))⁻¹)
         else su2Defect (U (b, t) * (U (b, ⟨L, Nat.lt_succ_self L⟩))⁻¹)) ≤
      ((L : ℝ) ^ 2 / 4) *
        ∑ b : SpatialBase L, ∑ j : Fin L, su2Defect (vertPlaqHol U b j) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have h1d := one_dim_dirichlet_poincare_two_sided hL
    (fun t => Real.sqrt (su2Defect (U (b, t) * (U (b, 0))⁻¹)))
    (fun t => Real.sqrt (su2Defect (U (b, t) * (U (b, ⟨L, Nat.lt_succ_self L⟩))⁻¹)))
    (fun j => Real.sqrt (su2Defect (vertPlaqHol U b j)))
    (fun _ => Real.sqrt_nonneg _)
    (fun _ => Real.sqrt_nonneg _)
    (su2_column_telescope_bot (fun t => U (b, t)))
    (su2_column_telescope_top (fun t => U (b, t)))
  have hlhs :
      ∑ t : Fin (L + 1),
        (if t.val ≤ L / 2 then (Real.sqrt (su2Defect (U (b, t) * (U (b, 0))⁻¹))) ^ 2
         else (Real.sqrt (su2Defect (U (b, t) * (U (b, ⟨L, Nat.lt_succ_self L⟩))⁻¹))) ^ 2) =
      ∑ t : Fin (L + 1),
        (if t.val ≤ L / 2 then su2Defect (U (b, t) * (U (b, 0))⁻¹)
         else su2Defect (U (b, t) * (U (b, ⟨L, Nat.lt_succ_self L⟩))⁻¹)) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> exact Real.sq_sqrt (su2Defect_nonneg _)
  have hrhs :
      ∑ j : Fin L, (Real.sqrt (su2Defect (vertPlaqHol U b j))) ^ 2 =
      ∑ j : Fin L, su2Defect (vertPlaqHol U b j) :=
    Finset.sum_congr rfl fun j _ => Real.sq_sqrt (su2Defect_nonneg _)
  rw [hlhs, hrhs] at h1d
  exact h1d

/-- **Global All-Field Nonlinear `SU(2)` Within-Block Coercivity with Flat Coarse Boundary
    (`box4_global_nonlinear_coercivity_flat_bdry`):**
    For any `L ≥ 2` and ANY `U : SpatialBase L × Fin (L + 1) → SU2Mat` with fixed flat boundary
    `U (b, 0) = 1` and `U (b, L) = 1`:
    `∑ b, ∑ t, su2Defect (U (b, t)) ≤ (L^2 / 4) * ∑ b, ∑ j, su2Defect (vertPlaqHol U b j)`. -/
theorem box4_global_nonlinear_coercivity_flat_bdry {L : ℕ} (hL : 2 ≤ L)
    (U : SpatialBase L × Fin (L + 1) → SU2Mat)
    (hbot : ∀ b : SpatialBase L, U (b, 0) = 1)
    (htop : ∀ b : SpatialBase L, U (b, ⟨L, Nat.lt_succ_self L⟩) = 1) :
    ∑ b : SpatialBase L, ∑ t : Fin (L + 1), su2Defect (U (b, t)) ≤
      ((L : ℝ) ^ 2 / 4) *
        ∑ b : SpatialBase L, ∑ j : Fin L, su2Defect (vertPlaqHol U b j) := by
  have h := box4_global_nonlinear_coercivity_general_bdry hL U
  have hsimp :
      ∑ b : SpatialBase L, ∑ t : Fin (L + 1),
        (if t.val ≤ L / 2 then su2Defect (U (b, t) * (U (b, 0))⁻¹)
         else su2Defect (U (b, t) * (U (b, ⟨L, Nat.lt_succ_self L⟩))⁻¹)) =
      ∑ b : SpatialBase L, ∑ t : Fin (L + 1), su2Defect (U (b, t)) := by
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => ?_
    rw [hbot b, htop b, inv_one, mul_one, ite_self]
  rwa [hsimp] at h

-- Linearized 1D telescoping along a column
private lemma real_column_telescope_bot {L : ℕ} (v : Fin (L + 1) → ℝ) (h0 : v 0 = 0) :
    ∀ t : Fin (L + 1),
      |v t| ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < t.val),
        |v j.castSucc - v j.succ| := by
  intro ⟨k, hk⟩
  induction k with
  | zero =>
    have hzero : (⟨0, hk⟩ : Fin (L + 1)) = 0 := rfl
    rw [hzero, h0, abs_zero]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  | succ k ih =>
    have hkL : k < L := Nat.lt_of_succ_lt_succ hk
    have hk_succ : k < L + 1 := Nat.lt_trans hkL (Nat.lt_succ_self L)
    let j₀ : Fin L := ⟨k, hkL⟩
    have htri : |v ⟨k + 1, hk⟩| ≤ |v j₀.castSucc - v j₀.succ| + |v ⟨k, hk_succ⟩| := by
      have h1 : j₀.castSucc = ⟨k, hk_succ⟩ := rfl
      have h2 : j₀.succ = ⟨k + 1, hk⟩ := rfl
      rw [h1, h2]
      have hsub : v ⟨k + 1, hk⟩ = -(v ⟨k, hk_succ⟩ - v ⟨k + 1, hk⟩) + v ⟨k, hk_succ⟩ := by ring
      calc
        |v ⟨k + 1, hk⟩|
            = |-(v ⟨k, hk_succ⟩ - v ⟨k + 1, hk⟩) + v ⟨k, hk_succ⟩| := congrArg abs hsub
        _ ≤ |-(v ⟨k, hk_succ⟩ - v ⟨k + 1, hk⟩)| + |v ⟨k, hk_succ⟩| := abs_add_le _ _
        _ = |v ⟨k, hk_succ⟩ - v ⟨k + 1, hk⟩| + |v ⟨k, hk_succ⟩| := by rw [abs_neg]
    have hfilter :
        Finset.univ.filter (fun j : Fin L => j.val < k + 1) =
        insert j₀ (Finset.univ.filter (fun j : Fin L => j.val < k)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, j₀]
      omega
    have hj₀_not : j₀ ∉ Finset.univ.filter (fun j : Fin L => j.val < k) := by
      simp [j₀]
    rw [hfilter, Finset.sum_insert hj₀_not]
    linarith [ih hk_succ]

private lemma real_column_telescope_top {L : ℕ} (v : Fin (L + 1) → ℝ)
    (hL0 : v ⟨L, Nat.lt_succ_self L⟩ = 0) :
    ∀ t : Fin (L + 1),
      |v t| ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin L => t.val ≤ j.val),
        |v j.castSucc - v j.succ| := by
  intro t
  suffices h : ∀ d : ℕ, ∀ t : Fin (L + 1), L - t.val = d →
      |v t| ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin L => t.val ≤ j.val),
        |v j.castSucc - v j.succ| from h (L - t.val) t rfl
  intro d
  induction d with
  | zero =>
    intro t ht
    have htL : t = ⟨L, Nat.lt_succ_self L⟩ := by
      apply Fin.ext; dsimp only; have := t.isLt; omega
    rw [htL, hL0, abs_zero]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  | succ d ih =>
    intro t ht
    have htlt : t.val < L := by have := t.isLt; omega
    let j₀ : Fin L := ⟨t.val, htlt⟩
    let t' : Fin (L + 1) := j₀.succ
    have htri : |v t| ≤ |v j₀.castSucc - v j₀.succ| + |v t'| := by
      have h1 : j₀.castSucc = t := Fin.ext rfl
      rw [h1]
      have hsub : v t = (v t - v t') + v t' := by ring
      calc
        |v t| = |(v t - v t') + v t'| := congrArg abs hsub
        _ ≤ |v t - v t'| + |v t'| := abs_add_le _ _
    have hfilter :
        Finset.univ.filter (fun j : Fin L => t.val ≤ j.val) =
        insert j₀ (Finset.univ.filter (fun j : Fin L => t'.val ≤ j.val)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
        j₀, t', Fin.val_succ]
      omega
    have hj₀_not : j₀ ∉ Finset.univ.filter (fun j : Fin L => t'.val ≤ j.val) := by
      simp [j₀, t']
    rw [hfilter, Finset.sum_insert hj₀_not]
    have ht'd : L - t'.val = d := by simp [t', j₀]; omega
    linarith [ih t' ht'd]

/-- Pinned temporal Wilson columns have the Dirichlet floor `4 / L²`.
    The index can include every active spatial link in an arbitrary finite packing.
    The lower bound is independent of the number and shape of its spatial cells. -/
theorem temporal_columns_dirichlet_floor {ι : Type*} [Fintype ι] {L : ℕ} (hL : 2 ≤ L)
    (A : ι × Fin (L + 1) → (Fin 3 → ℝ))
    (hbot : ∀ b : ι, A (b, 0) = 0)
    (htop : ∀ b : ι, A (b, ⟨L, Nat.lt_succ_self L⟩) = 0) :
    (4 / (L : ℝ) ^ 2) * (∑ b : ι, ∑ t : Fin (L + 1), normSq3 (A (b, t))) ≤
      ∑ b : ι, ∑ j : Fin L, normSq3 (vertLinCurv A b j) := by
  have hLpos : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have hcore :
      ∑ b : ι, ∑ t : Fin (L + 1), normSq3 (A (b, t)) ≤
        ((L : ℝ) ^ 2 / 4) * ∑ b : ι, ∑ j : Fin L, normSq3 (vertLinCurv A b j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have hper_color : ∀ a : Fin 3,
        ∑ t : Fin (L + 1), (A (b, t) a) ^ 2 ≤
          ((L : ℝ) ^ 2 / 4) * ∑ j : Fin L, (vertLinCurv A b j a) ^ 2 := by
      intro a
      have h1d := one_dim_dirichlet_poincare_sharp hL
        (fun t => |A (b, t) a|)
        (fun j => |A (b, j.castSucc) a - A (b, j.succ) a|)
        (fun _ => abs_nonneg _)
        (real_column_telescope_bot (fun t => A (b, t) a) (by simp [hbot b]))
        (real_column_telescope_top (fun t => A (b, t) a) (by simp [htop b]))
      simpa only [sq_abs, vertLinCurv, Pi.sub_apply] using h1d
    calc
      ∑ t : Fin (L + 1), normSq3 (A (b, t))
          = ∑ t : Fin (L + 1), ∑ a : Fin 3, (A (b, t) a) ^ 2 :=
            Finset.sum_congr rfl fun t _ => normSq3_eq_sum _
      _ = ∑ a : Fin 3, ∑ t : Fin (L + 1), (A (b, t) a) ^ 2 := Finset.sum_comm
      _ ≤ ∑ a : Fin 3, ((L : ℝ) ^ 2 / 4) * ∑ j : Fin L, (vertLinCurv A b j a) ^ 2 :=
            Finset.sum_le_sum fun a _ => hper_color a
      _ = ((L : ℝ) ^ 2 / 4) * ∑ a : Fin 3, ∑ j : Fin L, (vertLinCurv A b j a) ^ 2 := by
            rw [← Finset.mul_sum]
      _ = ((L : ℝ) ^ 2 / 4) * ∑ j : Fin L, ∑ a : Fin 3, (vertLinCurv A b j a) ^ 2 := by
            rw [Finset.sum_comm]
      _ = ((L : ℝ) ^ 2 / 4) * ∑ j : Fin L, normSq3 (vertLinCurv A b j) := by
            congr 1
            exact Finset.sum_congr rfl fun j _ => (normSq3_eq_sum _).symm
  have hmul := mul_le_mul_of_nonneg_left hcore (show (0 : ℝ) ≤ 4 / (L : ℝ) ^ 2 by positivity)
  have hcancel : (4 / (L : ℝ) ^ 2) * ((L : ℝ) ^ 2 / 4) = 1 := by field_simp
  calc
    (4 / (L : ℝ) ^ 2) * (∑ b : ι, ∑ t : Fin (L + 1), normSq3 (A (b, t)))
        ≤ (4 / (L : ℝ) ^ 2) *
            (((L : ℝ) ^ 2 / 4) * ∑ b : ι, ∑ j : Fin L, normSq3 (vertLinCurv A b j)) := hmul
    _ = ∑ b : ι, ∑ j : Fin L, normSq3 (vertLinCurv A b j) := by
          rw [← mul_assoc, hcancel, one_mul]

/-- **Linearized Discrete Hodge / Yang–Mills Coercivity Bound on `Box4 L`
    (`box4_linearized_ym_spectral_gap`):**
    For any `L ≥ 2` and any `A : SpatialBase L × Fin (L + 1) → (Fin 3 → ℝ)` vanishing on the
    top/bottom coarse boundary (`A (b, 0) = 0`, `A (b, L) = 0`):
    `(4 / L^2) * ∑ b, ∑ t, normSq3 (A (b, t)) ≤ ∑ b, ∑ j, normSq3 (vertLinCurv A b j)`.
    In particular, the linearized 4D Yang–Mills quadratic form on `Box4 L` has spectral gap
    lower bound **`λ_min(L) ≥ 4 / L²`**. -/
theorem box4_linearized_ym_spectral_gap {L : ℕ} (hL : 2 ≤ L)
    (A : SpatialBase L × Fin (L + 1) → (Fin 3 → ℝ))
    (hbot : ∀ b : SpatialBase L, A (b, 0) = 0)
    (htop : ∀ b : SpatialBase L, A (b, ⟨L, Nat.lt_succ_self L⟩) = 0) :
    (4 / (L : ℝ) ^ 2) * (∑ b : SpatialBase L, ∑ t : Fin (L + 1), normSq3 (A (b, t))) ≤
      ∑ b : SpatialBase L, ∑ j : Fin L, normSq3 (vertLinCurv A b j) :=
  temporal_columns_dirichlet_floor hL A hbot htop

/-- Including any nonnegative spatial-plaquette energy `S_spatial ≥ 0` preserves the exact
    spectral gap lower bound `λ_min(L) ≥ 4 / L²`. -/
theorem box4_linearized_ym_spectral_gap_with_spatial {L : ℕ} (hL : 2 ≤ L)
    (A : SpatialBase L × Fin (L + 1) → (Fin 3 → ℝ))
    (hbot : ∀ b : SpatialBase L, A (b, 0) = 0)
    (htop : ∀ b : SpatialBase L, A (b, ⟨L, Nat.lt_succ_self L⟩) = 0)
    {S_spatial : ℝ} (hS : 0 ≤ S_spatial) :
    (4 / (L : ℝ) ^ 2) * (∑ b : SpatialBase L, ∑ t : Fin (L + 1), normSq3 (A (b, t))) ≤
      (∑ b : SpatialBase L, ∑ j : Fin L, normSq3 (vertLinCurv A b j)) + S_spatial := by
  linarith [box4_linearized_ym_spectral_gap hL A hbot htop]

end SharpDirichletCoercivity

-- ============================================================================
-- Part 3: General-`L` Small-Field Action, Haar Jacobian & Block Poincaré
-- ============================================================================

section GeneralLSmallFieldPoincare

private lemma two_link_plaq_quartic_approx {a₁ a₂ : Fin 3 → ℝ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2)
    (h1 : normSq3 a₁ ≤ r ^ 2) (h2 : normSq3 a₂ ≤ r ^ 2) :
    0 ≤ su2Defect (projSU2 a₁ * (projSU2 a₂)⁻¹) - (1 / 2 : ℝ) * normSq3 (a₁ - a₂) ∧
    su2Defect (projSU2 a₁ * (projSU2 a₂)⁻¹) - (1 / 2 : ℝ) * normSq3 (a₁ - a₂) ≤
      (1 / 2 : ℝ) * r ^ 4 := by
  have h1le : normSq3 a₁ ≤ 1 := h1.trans (by nlinarith)
  have h2le : normSq3 a₂ ≤ 1 := h2.trans (by nlinarith)
  have hq₁ : halfReTr (projSU2 a₁) = Real.sqrt (1 - normSq3 a₁) := halfReTr_projSU2 h1le
  have hq₂ : halfReTr (projSU2 a₂) = Real.sqrt (1 - normSq3 a₂) := halfReTr_projSU2 h2le
  have hv₁ : vec3Mat (projSU2 a₁) = a₁ := vec3Mat_projSU2 h1le
  have hv₂ : vec3Mat (projSU2 a₂) = a₂ := vec3Mat_projSU2 h2le
  have hid : su2Defect (projSU2 a₁ * (projSU2 a₂)⁻¹) - (1 / 2 : ℝ) * normSq3 (a₁ - a₂) =
      (1 / 2 : ℝ) * (halfReTr (projSU2 a₁) - halfReTr (projSU2 a₂)) ^ 2 := by
    have hmul := halfReTr_mul (projSU2 a₁) (projSU2 a₂)⁻¹
    rw [halfReTr_inv, vec3Mat_inv, hv₁, hv₂] at hmul
    have hsq₁ := halfReTr_sq_add_normSq3 (projSU2 a₁)
    have hsq₂ := halfReTr_sq_add_normSq3 (projSU2 a₂)
    rw [hv₁] at hsq₁
    rw [hv₂] at hsq₂
    have hdiff : normSq3 (a₁ - a₂) = normSq3 a₁ - 2 * dot3 a₁ a₂ + normSq3 a₂ := by
      unfold normSq3 dot3; simp only [Pi.sub_apply]; ring
    have hdotneg : dot3 a₁ (-a₂) = -dot3 a₁ a₂ := by
      unfold dot3; simp only [Pi.neg_apply]; ring
    unfold su2Defect
    rw [hmul, hdotneg, hdiff]
    linarith
  rw [hid]
  constructor
  · positivity
  · have hq1_nonneg : 0 ≤ halfReTr (projSU2 a₁) := by rw [hq₁]; exact Real.sqrt_nonneg _
    have hq2_nonneg : 0 ≤ halfReTr (projSU2 a₂) := by rw [hq₂]; exact Real.sqrt_nonneg _
    have hle1 : halfReTr (projSU2 a₁) ≤ 1 := (halfReTr_mem_Icc _).2
    have hle2 : halfReTr (projSU2 a₂) ≤ 1 := (halfReTr_mem_Icc _).2
    have hsq1 := halfReTr_sq_add_normSq3 (projSU2 a₁)
    have hsq2 := halfReTr_sq_add_normSq3 (projSU2 a₂)
    rw [hv₁] at hsq1
    rw [hv₂] at hsq2
    have hd1 : 1 - halfReTr (projSU2 a₁) ≤ r ^ 2 := by nlinarith
    have hd2 : 1 - halfReTr (projSU2 a₂) ≤ r ^ 2 := by nlinarith
    have hdiff_le : |halfReTr (projSU2 a₁) - halfReTr (projSU2 a₂)| ≤ r ^ 2 := by
      rw [abs_le]; constructor <;> linarith
    have hsq_le : (halfReTr (projSU2 a₁) - halfReTr (projSU2 a₂)) ^ 2 ≤ r ^ 4 := by
      rw [← sq_abs]
      have := pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
      linarith
    linarith

/-- **Exact Vertical-Plaquette Quartic Action Approximation on `Box4 L`
    (`box4_vert_plaq_quartic_approx`):**
    Because every vertical plaquette has only 2 non-trivial links in temporal-axial gauge,
    the cubic non-Abelian error vanishes identically and on `normSq3 (A _) ≤ r^2` (`0 ≤ r ≤ 1/2`):
    `0 ≤ ∑ b, ∑ j, (su2Defect (vertPlaqHol (projSU2 ∘ A) b j) - (1/2) * normSq3 (vertLinCurv A b j))`
    `  ≤ (1 / 2) * (vertPlaqCount L : ℝ) * r^4`. -/
theorem box4_vert_plaq_quartic_approx (L : ℕ)
    (A : SpatialBase L × Fin (L + 1) → (Fin 3 → ℝ))
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2)
    (hbd : ∀ b : SpatialBase L, ∀ t : Fin (L + 1), normSq3 (A (b, t)) ≤ r ^ 2) :
    0 ≤ (∑ b : SpatialBase L, ∑ j : Fin L, su2Defect (vertPlaqHol (projSU2 ∘ A) b j)) -
          (1 / 2 : ℝ) * (∑ b : SpatialBase L, ∑ j : Fin L, normSq3 (vertLinCurv A b j)) ∧
    (∑ b : SpatialBase L, ∑ j : Fin L, su2Defect (vertPlaqHol (projSU2 ∘ A) b j)) -
          (1 / 2 : ℝ) * (∑ b : SpatialBase L, ∑ j : Fin L, normSq3 (vertLinCurv A b j)) ≤
      (1 / 2 : ℝ) * (vertPlaqCount L : ℝ) * r ^ 4 := by
  have hrewrite :
      (∑ b : SpatialBase L, ∑ j : Fin L, su2Defect (vertPlaqHol (projSU2 ∘ A) b j)) -
        (1 / 2 : ℝ) * (∑ b : SpatialBase L, ∑ j : Fin L, normSq3 (vertLinCurv A b j)) =
      ∑ b : SpatialBase L, ∑ j : Fin L,
        (su2Defect (vertPlaqHol (projSU2 ∘ A) b j) - (1 / 2 : ℝ) * normSq3 (vertLinCurv A b j)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hrewrite]
  have hper : ∀ b : SpatialBase L, ∀ j : Fin L,
      0 ≤ su2Defect (vertPlaqHol (projSU2 ∘ A) b j) - (1 / 2 : ℝ) * normSq3 (vertLinCurv A b j) ∧
      su2Defect (vertPlaqHol (projSU2 ∘ A) b j) - (1 / 2 : ℝ) * normSq3 (vertLinCurv A b j) ≤
        (1 / 2 : ℝ) * r ^ 4 := fun b j =>
    two_link_plaq_quartic_approx hr0 hr (hbd b j.castSucc) (hbd b j.succ)
  constructor
  · exact Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun j _ => (hper b j).1
  · calc
      ∑ b : SpatialBase L, ∑ j : Fin L,
          (su2Defect (vertPlaqHol (projSU2 ∘ A) b j) - (1 / 2 : ℝ) * normSq3 (vertLinCurv A b j))
          ≤ ∑ _b : SpatialBase L, ∑ _j : Fin L, ((1 / 2 : ℝ) * r ^ 4) :=
            Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun j _ => (hper b j).2
      _ = (1 / 2 : ℝ) * (vertPlaqCount L : ℝ) * r ^ 4 := by
            unfold vertPlaqCount
            rw [Fintype.card_prod]
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]
            ring

/-- **Exact `S³` Haar Log-Jacobian Oscillation on `Box4 L` (`box4_small_field_jacobian_osc`):**
    For `0 ≤ r ≤ 1 / 2` and `∀ e : IntSpatialLink L, normSq3 (A e) ≤ r^2`,
    `0 ≤ ∑ e : IntSpatialLink L, (-(1 / 2) * Real.log (1 - normSq3 (A e))) ≤ intLinkCount L * r^2`. -/
theorem box4_small_field_jacobian_osc (L : ℕ)
    (A : IntSpatialLink L → (Fin 3 → ℝ))
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2)
    (hbd : ∀ e : IntSpatialLink L, normSq3 (A e) ≤ r ^ 2) :
    0 ≤ ∑ e : IntSpatialLink L, (-(1 / 2 : ℝ) * Real.log (1 - normSq3 (A e))) ∧
    ∑ e : IntSpatialLink L, (-(1 / 2 : ℝ) * Real.log (1 - normSq3 (A e))) ≤
      (intLinkCount L : ℝ) * r ^ 2 := by
  have hper : ∀ e : IntSpatialLink L,
      0 ≤ -(1 / 2 : ℝ) * Real.log (1 - normSq3 (A e)) ∧
      -(1 / 2 : ℝ) * Real.log (1 - normSq3 (A e)) ≤ r ^ 2 := by
    intro e
    have ht0 : 0 ≤ normSq3 (A e) := normSq3_nonneg (A e)
    have htr : normSq3 (A e) ≤ r ^ 2 := hbd e
    have ht : normSq3 (A e) ≤ 1 / 2 := htr.trans (by nlinarith)
    have hb := neg_half_log_one_sub_bounds ht0 ht
    exact ⟨hb.1, hb.2.trans htr⟩
  constructor
  · exact Finset.sum_nonneg fun e _ => (hper e).1
  · calc
      ∑ e : IntSpatialLink L, (-(1 / 2 : ℝ) * Real.log (1 - normSq3 (A e)))
          ≤ ∑ _e : IntSpatialLink L, r ^ 2 := Finset.sum_le_sum fun e _ => (hper e).2
      _ = (intLinkCount L : ℝ) * r ^ 2 := by
            unfold intLinkCount
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Total small-field Holley–Stroock perturbation oscillation bound on `Box4 L` at scale `r = c / √β`:
    `osc_L L c β = 2 * 112 * totalPlaqCount L * c^3 / √β + intLinkCount L * c^2 / β`. -/
noncomputable def osc_L (L : ℕ) (c β : ℝ) : ℝ :=
  2 * 112 * (totalPlaqCount L : ℝ) * c ^ 3 / Real.sqrt β + (intLinkCount L : ℝ) * c ^ 2 / β

-- Coordinate equivalence and concrete vertical Yang–Mills Hessian on `Box4 L`

private lemma boxCoord_card (L : ℕ) :
    Fintype.card (IntSpatialLink L × Fin 3) = intLinkDof L := by
  unfold intLinkDof intLinkCount
  rw [Fintype.card_prod, Fintype.card_fin, mul_comm]

/-- Explicit coordinate equivalence `Fin (intLinkDof L) ≃ IntSpatialLink L × Fin 3`. -/
noncomputable def boxCoordEquiv (L : ℕ) :
    Fin (intLinkDof L) ≃ IntSpatialLink L × Fin 3 :=
  (Fintype.equivFinOfCardEq (boxCoord_card L)).symm

/-- Linear embedding of `x : Fin (intLinkDof L) → ℝ` into a temporal-axial Lie-algebra field
    on `Box4 L` vanishing on the top/bottom coarse boundary (`t = 0` and `t = L`). -/
noncomputable def boxCoordToField (L : ℕ) (x : Fin (intLinkDof L) → ℝ) :
    SpatialBase L × Fin (L + 1) → (Fin 3 → ℝ) :=
  fun bt a =>
    if h : 0 < bt.2.val ∧ bt.2.val < L then
      x (boxCoordEquiv L |>.symm ((bt.1, ⟨bt.2.val - 1, by omega⟩), a))
    else 0

lemma boxCoordToField_bot (L : ℕ) (x : Fin (intLinkDof L) → ℝ) (b : SpatialBase L) :
    boxCoordToField L x (b, 0) = 0 := by
  funext a; simp [boxCoordToField]

lemma boxCoordToField_top (L : ℕ) (x : Fin (intLinkDof L) → ℝ) (b : SpatialBase L) :
    boxCoordToField L x (b, ⟨L, Nat.lt_succ_self L⟩) = 0 := by
  funext a; simp [boxCoordToField]

lemma boxCoordToField_int (L : ℕ) (x : Fin (intLinkDof L) → ℝ)
    (b : SpatialBase L) (k : Fin (L - 1)) (a : Fin 3) :
    boxCoordToField L x (b, intTimeToFin k) a =
      x ((boxCoordEquiv L).symm ((b, k), a)) := by
  have hpos : 0 < (intTimeToFin k).val := intTimeToFin_pos k
  have hlt : (intTimeToFin k).val < L := intTimeToFin_lt k
  simp only [boxCoordToField, hpos, hlt, and_self, dite_true]
  apply congrArg x
  apply congrArg (boxCoordEquiv L).symm
  apply Prod.ext
  · apply Prod.ext rfl
    apply Fin.ext
    simp [intTimeToFin]
  · rfl

/-- Exact Euclidean isometry between `Fin (intLinkDof L) → ℝ` and interior `su(2)` fields on `Box4 L`. -/
theorem boxCoordToField_normSq (L : ℕ) (x : Fin (intLinkDof L) → ℝ) :
    ∑ b : SpatialBase L, ∑ t : Fin (L + 1), normSq3 (boxCoordToField L x (b, t)) =
      ∑ i : Fin (intLinkDof L), (x i) ^ 2 := by
  have hcol : ∀ b : SpatialBase L,
      ∑ t : Fin (L + 1), normSq3 (boxCoordToField L x (b, t)) =
        ∑ k : Fin (L - 1), ∑ a : Fin 3, (x ((boxCoordEquiv L).symm ((b, k), a))) ^ 2 := by
    intro b
    have hfilt :
        ∑ t : Fin (L + 1), normSq3 (boxCoordToField L x (b, t)) =
        ∑ t ∈ Finset.univ.filter (fun t : Fin (L + 1) => 0 < t.val ∧ t.val < L),
          normSq3 (boxCoordToField L x (b, t)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs with h
      · rfl
      · have h0 : boxCoordToField L x (b, t) = 0 := by
          funext a; unfold boxCoordToField; rw [dif_neg h]; rfl
        rw [h0]; unfold normSq3; simp
    rw [hfilt]
    have himg :
        Finset.univ.filter (fun t : Fin (L + 1) => 0 < t.val ∧ t.val < L) =
        Finset.univ.image (@intTimeToFin L) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨⟨t.val - 1, by omega⟩, Fin.ext ?_⟩
        simp [intTimeToFin]; omega
      · rintro ⟨k, rfl⟩
        exact ⟨intTimeToFin_pos k, intTimeToFin_lt k⟩
    rw [himg, Finset.sum_image (fun k₁ _ k₂ _ h => intTimeToFin_injective L h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [normSq3_eq_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [boxCoordToField_int]
  calc
    ∑ b : SpatialBase L, ∑ t : Fin (L + 1), normSq3 (boxCoordToField L x (b, t))
        = ∑ b : SpatialBase L, ∑ k : Fin (L - 1), ∑ a : Fin 3,
            (x ((boxCoordEquiv L).symm ((b, k), a))) ^ 2 :=
          Finset.sum_congr rfl fun b _ => hcol b
    _ = ∑ bk : IntSpatialLink L, ∑ a : Fin 3, (x ((boxCoordEquiv L).symm (bk, a))) ^ 2 := by
          exact (Fintype.sum_prod_type
            (fun bk : IntSpatialLink L => ∑ a : Fin 3, (x ((boxCoordEquiv L).symm (bk, a))) ^ 2)).symm
    _ = ∑ e : IntSpatialLink L × Fin 3, (x ((boxCoordEquiv L).symm e)) ^ 2 := by
          exact (Fintype.sum_prod_type
            (fun e : IntSpatialLink L × Fin 3 => (x ((boxCoordEquiv L).symm e)) ^ 2)).symm
    _ = ∑ i : Fin (intLinkDof L), (x i) ^ 2 :=
          Equiv.sum_comp (boxCoordEquiv L).symm (fun i => (x i) ^ 2)

private lemma boxCoordToField_eq_sum_single (L : ℕ) (x : Fin (intLinkDof L) → ℝ)
    (bt : SpatialBase L × Fin (L + 1)) (a : Fin 3) :
    boxCoordToField L x bt a =
      ∑ i : Fin (intLinkDof L), boxCoordToField L (Pi.single i 1) bt a * x i := by
  by_cases h : 0 < bt.2.val ∧ bt.2.val < L
  · let j : Fin (intLinkDof L) :=
      (boxCoordEquiv L).symm ((bt.1, ⟨bt.2.val - 1, by omega⟩), a)
    have hlhs : boxCoordToField L x bt a = x j := by simp [boxCoordToField, h, j]
    rw [hlhs, Finset.sum_eq_single j]
    · simp [boxCoordToField, h, j]
    · intro i _ hij
      have hne : j ≠ i := Ne.symm hij
      simp [boxCoordToField, h, j, Pi.single_eq_of_ne hne]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · have h0 : ∀ y, boxCoordToField L y bt a = 0 := fun y => by
      unfold boxCoordToField; rw [dif_neg h]
    simp [h0]

/-- Linearized vertical exterior-derivative matrix `d₁_vert` on `Box4 L`. -/
noncomputable def boxVertD1Matrix (L : ℕ) :
    Matrix (VertPlaq L × Fin 3) (Fin (intLinkDof L)) ℝ :=
  fun pa i => vertLinCurv (boxCoordToField L (Pi.single i 1)) pa.1.1 pa.1.2 pa.2

lemma boxVertD1Matrix_mulVec (L : ℕ) (x : Fin (intLinkDof L) → ℝ)
    (b : SpatialBase L) (j : Fin L) (a : Fin 3) :
    ((boxVertD1Matrix L).mulVec x) ((b, j), a) = vertLinCurv (boxCoordToField L x) b j a := by
  unfold Matrix.mulVec dotProduct boxVertD1Matrix vertLinCurv
  simp only [Pi.sub_apply]
  rw [boxCoordToField_eq_sum_single L x (b, j.castSucc) a,
    boxCoordToField_eq_sum_single L x (b, j.succ) a,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Concrete symmetric vertical Yang–Mills Hessian `H_vert(L) = d₁_vertᵀ d₁_vert` on `Box4 L`. -/
noncomputable def boxVertHessian (L : ℕ) :
    Matrix (Fin (intLinkDof L)) (Fin (intLinkDof L)) ℝ :=
  (boxVertD1Matrix L)ᵀ * boxVertD1Matrix L

/-- `boxVertHessian L` is real-symmetric (`IsHermitian`). -/
theorem boxVertHessian_isHermitian (L : ℕ) : (boxVertHessian L).IsHermitian := by
  unfold Matrix.IsHermitian boxVertHessian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]

/-- Exact quadratic-form identity for `boxVertHessian L`. -/
theorem boxVertHessian_quadForm (L : ℕ) (x : Fin (intLinkDof L) → ℝ) :
    dotProduct x ((boxVertHessian L).mulVec x) =
      ∑ b : SpatialBase L, ∑ j : Fin L, normSq3 (vertLinCurv (boxCoordToField L x) b j) := by
  unfold boxVertHessian
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  unfold dotProduct
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
  rw [normSq3_eq_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [boxVertD1Matrix_mulVec, sq]

/-- Exact coercivity `λ_min(L) ≥ 4 / L²` of the concrete vertical Yang–Mills Hessian `boxVertHessian L`
    for all `L ≥ 2`. -/
theorem boxVertHessian_coercive {L : ℕ} (hL : 2 ≤ L) (x : Fin (intLinkDof L) → ℝ) :
    (4 / (L : ℝ) ^ 2) * ∑ i : Fin (intLinkDof L), (x i) ^ 2 ≤
      dotProduct x ((boxVertHessian L).mulVec x) := by
  rw [boxVertHessian_quadForm, ← boxCoordToField_normSq]
  exact box4_linearized_ym_spectral_gap hL (boxCoordToField L x)
    (boxCoordToField_bot L x) (boxCoordToField_top L x)

/-- Eigenvalue lower bound for any symmetric matrix `M : Matrix (Fin N) (Fin N) ℝ` satisfying
    `(4 / L^2) * ∑ i, (x i)^2 ≤ ⟨x, M *ᵥ x⟩`. -/
theorem herm_eigenvalues_ge_four_div_sq {L N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM_symm : M.IsHermitian)
    (hM_coerc : ∀ x : Fin N → ℝ, (4 / (L : ℝ) ^ 2) * ∑ i : Fin N, (x i) ^ 2 ≤
      dotProduct x (M.mulVec x))
    (i : Fin N) :
    4 / (L : ℝ) ^ 2 ≤ hM_symm.eigenvalues i := by
  let O : Matrix (Fin N) (Fin N) ℝ := (hM_symm.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  have hO_t : Oᵀ * O = 1 := by
    have h : star O * O = 1 := hM_symm.eigenvectorUnitary.2.1
    simpa [O, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hdiag : Oᵀ * M * O = Matrix.diagonal hM_symm.eigenvalues := by
    have h := hM_symm.conjStarAlgAut_star_eigenvectorUnitary
    simpa [O, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Function.comp_def] using h
  let e_i : Fin N → ℝ := Pi.single i 1
  have hcoerc := hM_coerc (O.mulVec e_i)
  have hnorm : ∑ j : Fin N, (O.mulVec e_i j) ^ 2 = 1 := by
    have hdot : dotProduct (O.mulVec e_i) (O.mulVec e_i) = dotProduct e_i e_i := by
      calc
        dotProduct (O.mulVec e_i) (O.mulVec e_i)
            = dotProduct e_i (Oᵀ.mulVec (O.mulVec e_i)) := by
              rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
        _ = dotProduct e_i ((Oᵀ * O).mulVec e_i) := by rw [Matrix.mulVec_mulVec]
        _ = dotProduct e_i e_i := by rw [hO_t, Matrix.one_mulVec]
    have h1 : ∑ j : Fin N, (O.mulVec e_i j) ^ 2 = ∑ j : Fin N, (e_i j) ^ 2 := by
      simpa [dotProduct, sq] using hdot
    rw [h1, Finset.sum_eq_single i]
    · simp [e_i]
    · intro j _ hji; simp [e_i, Pi.single_eq_of_ne hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hquad : dotProduct (O.mulVec e_i) (M.mulVec (O.mulVec e_i)) = hM_symm.eigenvalues i := by
    calc
      dotProduct (O.mulVec e_i) (M.mulVec (O.mulVec e_i))
          = dotProduct (O.mulVec e_i) ((M * O).mulVec e_i) := by rw [Matrix.mulVec_mulVec]
      _ = dotProduct e_i (Oᵀ.mulVec ((M * O).mulVec e_i)) := by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      _ = dotProduct e_i ((Oᵀ * M * O).mulVec e_i) := by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct e_i ((Matrix.diagonal hM_symm.eigenvalues).mulVec e_i) := by rw [hdiag]
      _ = ∑ j : Fin N, hM_symm.eigenvalues j * (e_i j) ^ 2 := by
            unfold dotProduct
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Matrix.mulVec_diagonal]; ring
      _ = hM_symm.eigenvalues i := by
            rw [Finset.sum_eq_single i]
            · simp [e_i]
            · intro j _ hji; simp [e_i, Pi.single_eq_of_ne hji]
            · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hnorm, hquad, mul_one] at hcoerc
  exact hcoerc

/-- **General-`L` Small-Field Multi-Link Block Poincaré Inequality
    (`box4_small_field_block_poincare_general_L`):**
    For any `L ≥ 2`, `N : ℕ`, symmetric Hessian `M : Matrix (Fin N) (Fin N) ℝ` with
    `(4 / L^2) * ∑ i, (x i)^2 ≤ ⟨x, M *ᵥ x⟩` (covering both `boxVertHessian L` and
    `boxVertHessian L + M_spatial` for any PSD spatial Hessian), `c > 0`, `β > 0`,
    positive eigenbasis box half-widths `r : Fin N → ℝ`, measurable perturbation `W`
    bounded on `eigenBox O r` with oscillation `w_max - w_min ≤ osc_L L c β`, and any
    `ContDiff ℝ 1 f`:
    `probVariance μ f ≤ (L^2 / (4 * β)) * Real.exp (osc_L L c β) * ∫ x, euclidGradSq f x ∂μ`. -/
theorem box4_small_field_block_poincare_general_L {L N : ℕ} (hL : 2 ≤ L)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM_symm : M.IsHermitian)
    (hM_coerc : ∀ x : Fin N → ℝ, (4 / (L : ℝ) ^ 2) * ∑ i : Fin N, (x i) ^ 2 ≤
      dotProduct x (M.mulVec x))
    {c β w_min w_max : ℝ} (hβ : 0 < β)
    {r : Fin N → ℝ} (hr : ∀ i, 0 < r i)
    {W : (Fin N → ℝ) → ℝ}
    (hW_meas : AEStronglyMeasurable W
      (truncatedGaussianSPDMeasure N (hM_symm.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
        (fun i => β * hM_symm.eigenvalues i) r))
    (hW_bounds : ∀ x ∈ eigenBox (hM_symm.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) r,
      w_min ≤ W x ∧ W x ≤ w_max)
    (hosc : w_max - w_min ≤ osc_L L c β)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) :
    let O : Matrix (Fin N) (Fin N) ℝ := (hM_symm.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
    let γ_E := truncatedGaussianSPDMeasure N O (fun i => β * hM_symm.eigenvalues i) r
    let μ := perturbedMeasure γ_E W
    letI : IsProbabilityMeasure γ_E := isProbabilityMeasure_truncatedGaussianSPD O hr
    letI : IsProbabilityMeasure μ :=
      isProbabilityMeasure_perturbedMeasure γ_E hW_meas
        ((truncatedGaussianSPDMeasure_ae_mem_eigenBox O hr).mono fun x hx => (hW_bounds x hx).1)
        ((truncatedGaussianSPDMeasure_ae_mem_eigenBox O hr).mono fun x hx => (hW_bounds x hx).2)
    probVariance μ f ≤
      ((L : ℝ) ^ 2 / (4 * β)) * Real.exp (osc_L L c β) * ∫ x, euclidGradSq f x ∂μ := by
  let O : Matrix (Fin N) (Fin N) ℝ := (hM_symm.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  have hO : O * Oᵀ = 1 := by
    have h : O * star O = 1 := hM_symm.eigenvectorUnitary.2.2
    simpa [O, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hlam_min_pos : 0 < 4 * β / (L : ℝ) ^ 2 := by positivity
  have hlam : ∀ i : Fin N, 4 * β / (L : ℝ) ^ 2 ≤ β * hM_symm.eigenvalues i := by
    intro i
    have heig := herm_eigenvalues_ge_four_div_sq hM_symm hM_coerc i
    have hmul := mul_le_mul_of_nonneg_left heig hβ.le
    linarith [show β * (4 / (L : ℝ) ^ 2) = 4 * β / (L : ℝ) ^ 2 by ring]
  have hpi := perturbed_spd_gaussian_poincare hO hlam_min_pos hlam hr hW_meas hW_bounds hf
  have hcoeff_eq :
      Real.exp (w_max - w_min) / (4 * β / (L : ℝ) ^ 2) =
      ((L : ℝ) ^ 2 / (4 * β)) * Real.exp (w_max - w_min) := by
    field_simp
  have hexp_le : Real.exp (w_max - w_min) ≤ Real.exp (osc_L L c β) :=
    Real.exp_le_exp.mpr hosc
  have hint_nonneg : 0 ≤ ∫ x, euclidGradSq f x ∂
      (perturbedMeasure (truncatedGaussianSPDMeasure N O (fun i => β * hM_symm.eigenvalues i) r) W) :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hstep :
      ((L : ℝ) ^ 2 / (4 * β)) * Real.exp (w_max - w_min) ≤
      ((L : ℝ) ^ 2 / (4 * β)) * Real.exp (osc_L L c β) :=
    mul_le_mul_of_nonneg_left hexp_le (by positivity)
  dsimp only
  calc
    probVariance (perturbedMeasure (truncatedGaussianSPDMeasure N O
        (fun i => β * hM_symm.eigenvalues i) r) W) f
        ≤ (Real.exp (w_max - w_min) / (4 * β / (L : ℝ) ^ 2)) *
            ∫ x, euclidGradSq f x ∂(perturbedMeasure (truncatedGaussianSPDMeasure N O
              (fun i => β * hM_symm.eigenvalues i) r) W) := hpi
    _ = ((L : ℝ) ^ 2 / (4 * β)) * Real.exp (w_max - w_min) *
            ∫ x, euclidGradSq f x ∂(perturbedMeasure (truncatedGaussianSPDMeasure N O
              (fun i => β * hM_symm.eigenvalues i) r) W) := by rw [hcoeff_eq]
    _ ≤ ((L : ℝ) ^ 2 / (4 * β)) * Real.exp (osc_L L c β) *
            ∫ x, euclidGradSq f x ∂(perturbedMeasure (truncatedGaussianSPDMeasure N O
              (fun i => β * hM_symm.eigenvalues i) r) W) :=
          mul_le_mul_of_nonneg_right hstep hint_nonneg

/-- Concrete specialization of `box4_small_field_block_poincare_general_L` to the
    `intLinkDof L`-dimensional vertical Yang–Mills Hessian `boxVertHessian L` on `Box4 L`
    with eigenbasis box half-width `r_i = c / √(intLinkDof L * β)`. -/
theorem box4_small_field_block_poincare_concrete {L : ℕ} (hL : 2 ≤ L)
    {c β w_min w_max : ℝ} (hc : 0 < c) (hβ : (16 * c) ^ 2 ≤ β)
    {W : (Fin (intLinkDof L) → ℝ) → ℝ}
    (hW_meas : AEStronglyMeasurable W
      (truncatedGaussianSPDMeasure (intLinkDof L)
        ((boxVertHessian_isHermitian L).eigenvectorUnitary : Matrix (Fin (intLinkDof L)) (Fin (intLinkDof L)) ℝ)
        (fun i => β * (boxVertHessian_isHermitian L).eigenvalues i)
        (fun _ => c / Real.sqrt ((intLinkDof L : ℝ) * β))))
    (hW_bounds : ∀ x ∈ eigenBox
      ((boxVertHessian_isHermitian L).eigenvectorUnitary : Matrix (Fin (intLinkDof L)) (Fin (intLinkDof L)) ℝ)
      (fun _ => c / Real.sqrt ((intLinkDof L : ℝ) * β)),
      w_min ≤ W x ∧ W x ≤ w_max)
    (hosc : w_max - w_min ≤ osc_L L c β)
    {f : (Fin (intLinkDof L) → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) :
    let O : Matrix (Fin (intLinkDof L)) (Fin (intLinkDof L)) ℝ :=
      ((boxVertHessian_isHermitian L).eigenvectorUnitary : Matrix (Fin (intLinkDof L)) (Fin (intLinkDof L)) ℝ)
    let r : Fin (intLinkDof L) → ℝ := fun _ => c / Real.sqrt ((intLinkDof L : ℝ) * β)
    let γ_E := truncatedGaussianSPDMeasure (intLinkDof L) O
      (fun i => β * (boxVertHessian_isHermitian L).eigenvalues i) r
    let μ := perturbedMeasure γ_E W
    letI : IsProbabilityMeasure γ_E := isProbabilityMeasure_truncatedGaussianSPD O (by
      intro _; have hβpos : 0 < β := lt_of_lt_of_le (by positivity) hβ
      have hL1 : 0 < L - 1 := by omega
      have hNpos : 0 < intLinkDof L := by rw [intLinkDof_eq]; positivity
      exact div_pos hc (Real.sqrt_pos.mpr (by positivity)))
    letI : IsProbabilityMeasure μ :=
      isProbabilityMeasure_perturbedMeasure γ_E hW_meas
        ((truncatedGaussianSPDMeasure_ae_mem_eigenBox O _).mono fun x hx => (hW_bounds x hx).1)
        ((truncatedGaussianSPDMeasure_ae_mem_eigenBox O _).mono fun x hx => (hW_bounds x hx).2)
    probVariance μ f ≤
      ((L : ℝ) ^ 2 / (4 * β)) * Real.exp (osc_L L c β) * ∫ x, euclidGradSq f x ∂μ := by
  have hβpos : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hL1 : 0 < L - 1 := by omega
  have hNpos : 0 < intLinkDof L := by rw [intLinkDof_eq]; positivity
  have hr : ∀ _ : Fin (intLinkDof L), 0 < c / Real.sqrt ((intLinkDof L : ℝ) * β) :=
    fun _ => div_pos hc (Real.sqrt_pos.mpr (by positivity))
  exact box4_small_field_block_poincare_general_L hL (boxVertHessian_isHermitian L)
    (boxVertHessian_coercive hL) hβpos hr hW_meas hW_bounds hosc hf

end GeneralLSmallFieldPoincare

-- ============================================================================
-- Part 4: Exact Quantitative Failure / Obstruction Theorems as `L → ∞`
-- ============================================================================

section AsymptoticObstructions

/-- Lower bound `3 * (L - 1) * L^3 ≤ intLinkCount L` for all `L : ℕ`. -/
lemma intLinkCount_ge (L : ℕ) : 3 * (L - 1) * L ^ 3 ≤ intLinkCount L := by
  rw [intLinkCount_eq]
  have h1 : L ^ 2 ≤ (L + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ L) 2
  calc
    3 * (L - 1) * L ^ 3 = 3 * L * L ^ 2 * (L - 1) := by ring
    _ ≤ 3 * L * (L + 1) ^ 2 * (L - 1) := by
          exact Nat.mul_le_mul_right (L - 1) (Nat.mul_le_mul_left (3 * L) h1)

/-- Lower bound `9 * L^4 ≤ intLinkDof L` for all `L ≥ 2`. -/
lemma intLinkDof_ge {L : ℕ} (hL : 2 ≤ L) : 9 * L ^ 4 ≤ intLinkDof L := by
  rw [intLinkDof_eq]
  have hpoly : L ^ 3 ≤ (L + 1) ^ 2 * (L - 1) := by
    zify [show 1 ≤ L by omega]
    nlinarith
  calc
    9 * L ^ 4 = 9 * L * L ^ 3 := by ring
    _ ≤ 9 * L * ((L + 1) ^ 2 * (L - 1)) := Nat.mul_le_mul_left (9 * L) hpoly
    _ = 9 * L * (L + 1) ^ 2 * (L - 1) := by ring

/-- `osc_L` is bounded below by the Haar Jacobian term `intLinkCount L * c^2 / β`. -/
lemma osc_L_ge_jac (L : ℕ) {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    (intLinkCount L : ℝ) * c ^ 2 / β ≤ osc_L L c β := by
  unfold osc_L
  have h1 : 0 ≤ 2 * 112 * (totalPlaqCount L : ℝ) * c ^ 3 / Real.sqrt β := by positivity
  linarith

/-- `osc_L` is bounded below by the cubic action term `1344 * L^4 * c^3 / √β`. -/
lemma osc_L_ge_cubic (L : ℕ) {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    1344 * (L : ℝ) ^ 4 * c ^ 3 / Real.sqrt β ≤ osc_L L c β := by
  unfold osc_L
  have hjac : 0 ≤ (intLinkCount L : ℝ) * c ^ 2 / β := by positivity
  have htp : 6 * (L : ℝ) ^ 4 ≤ (totalPlaqCount L : ℝ) := by
    unfold totalPlaqCount
    push_cast
    have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    nlinarith [sq_nonneg (L : ℝ)]
  have hcub : 1344 * (L : ℝ) ^ 4 * c ^ 3 / Real.sqrt β ≤
      2 * 112 * (totalPlaqCount L : ℝ) * c ^ 3 / Real.sqrt β := by
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg β)
    have hc3 : 0 ≤ c ^ 3 := by positivity
    nlinarith
  linarith

/-- **Obstruction 1 (`holley_stroock_oscillation_blowup_as_L_grows`):**
    For fixed `c > 0` and ANY coupling schedule `β : ℕ → ℝ` satisfying
    `∀ᶠ L in atTop, 0 < β L ∧ β L ≤ C * (L : ℝ)^4` (`C > 0`), the Holley–Stroock
    perturbation oscillation blows up at least quadratically (`≥ (1344 * c^3 / √C) * L^2`):
    `Tendsto (fun L => osc_L L c (β L)) atTop atTop`. -/
theorem holley_stroock_oscillation_blowup_as_L_grows {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (β : ℕ → ℝ) (hβ : ∀ᶠ L : ℕ in atTop, 0 < β L ∧ β L ≤ C * (L : ℝ) ^ 4) :
    Tendsto (fun L : ℕ => osc_L L c (β L)) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  filter_upwards [hβ, Filter.eventually_ge_atTop (max 2 (Nat.ceil (Real.sqrt (max 0 B * Real.sqrt C / (1344 * c ^ 3))) + 1))] with L hβL hL
  have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hsqrt_le : Real.sqrt (β L) ≤ Real.sqrt C * (L : ℝ) ^ 2 := by
    calc
      Real.sqrt (β L) ≤ Real.sqrt (C * (L : ℝ) ^ 4) := Real.sqrt_le_sqrt hβL.2
      _ = Real.sqrt C * Real.sqrt (((L : ℝ) ^ 2) ^ 2) := by
            rw [Real.sqrt_mul hC.le]; congr 2; ring
      _ = Real.sqrt C * (L : ℝ) ^ 2 := by rw [Real.sqrt_sq (sq_nonneg _)]
  have hlb : (1344 * c ^ 3 / Real.sqrt C) * (L : ℝ) ^ 2 ≤ osc_L L c (β L) := by
    have h1 := osc_L_ge_cubic L hc hβL.1
    have h2 : 1344 * (L : ℝ) ^ 4 * c ^ 3 / (Real.sqrt C * (L : ℝ) ^ 2) ≤
        1344 * (L : ℝ) ^ 4 * c ^ 3 / Real.sqrt (β L) :=
      div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hβL.1) hsqrt_le
    have h3 : 1344 * (L : ℝ) ^ 4 * c ^ 3 / (Real.sqrt C * (L : ℝ) ^ 2) =
        (1344 * c ^ 3 / Real.sqrt C) * (L : ℝ) ^ 2 := by
      have hCne : Real.sqrt C ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hC)
      have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
      field_simp
    linarith
  have hLge : Real.sqrt (max 0 B * Real.sqrt C / (1344 * c ^ 3)) ≤ (L : ℝ) := by
    have hceil : Nat.ceil (Real.sqrt (max 0 B * Real.sqrt C / (1344 * c ^ 3))) ≤ L :=
      le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hL)
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
  have hsq : max 0 B * Real.sqrt C / (1344 * c ^ 3) ≤ (L : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hLge 2
    rwa [Real.sq_sqrt (by positivity)] at this
  have hB : max 0 B ≤ (1344 * c ^ 3 / Real.sqrt C) * (L : ℝ) ^ 2 := by
    have hpos : 0 < 1344 * c ^ 3 / Real.sqrt C := div_pos (by positivity) (Real.sqrt_pos.mpr hC)
    have hmul := mul_le_mul_of_nonneg_left hsq hpos.le
    have hcancel : (1344 * c ^ 3 / Real.sqrt C) * (max 0 B * Real.sqrt C / (1344 * c ^ 3)) = max 0 B := by
      have hCne : Real.sqrt C ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hC)
      have hcne : c ≠ 0 := ne_of_gt hc
      field_simp
    linarith
  exact le_trans (le_max_right 0 B) (le_trans hB hlb)

/-- **Corollary (`holley_stroock_oscillation_blowup_log_af`):**
    Under logarithmic asymptotic freedom `β(L) = b₀ * Real.log L` (`b₀ > 0`),
    `osc_L L c (b₀ * Real.log L) → +∞` as `L → ∞`. -/
theorem holley_stroock_oscillation_blowup_log_af {c b₀ : ℝ} (hc : 0 < c) (hb₀ : 0 < b₀) :
    Tendsto (fun L : ℕ => osc_L L c (b₀ * Real.log (L : ℝ))) atTop atTop := by
  refine holley_stroock_oscillation_blowup_as_L_grows hc hb₀ (fun L => b₀ * Real.log (L : ℝ)) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with L hL
  have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hL1 : (1 : ℝ) < (L : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (L : ℝ) := Real.log_pos hL1
  have hlog_le : Real.log (L : ℝ) ≤ (L : ℝ) ^ 4 := by
    have h1 : Real.log (L : ℝ) ≤ (L : ℝ) := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h2 : (L : ℝ) ≤ (L : ℝ) ^ 4 := by
      have hsq : (4 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (L : ℝ)]
    exact h1.trans h2
  exact ⟨mul_pos hb₀ hlog_pos, mul_le_mul_of_nonneg_left hlog_le hb₀.le⟩

/-- Naive `ℓ²`-to-`ℓ∞` eigenbasis box half-width `r_mode L c β = c / √(N(L) * β)`. -/
noncomputable def r_mode (L : ℕ) (c β : ℝ) : ℝ :=
  c / Real.sqrt ((intLinkDof L : ℝ) * β)

/-- Lowest-mode Gaussian standard deviation `σ_max L β = L / (2 * √β)` corresponding to
    `λ_min(L) = 4 / L²`. -/
noncomputable def sigma_max (L : ℕ) (β : ℝ) : ℝ :=
  (L : ℝ) / (2 * Real.sqrt β)

/-- **Obstruction 2 (`eigenbasis_box_width_subgaussian_failure`):**
    For all `L ≥ 2`, `c > 0`, `β > 0`:
    1. Exact ratio `r_mode L c β / sigma_max L β = 2 * c / (L * √(N L))` (independent of `β`).
    2. Cubic decay bound `r_mode L c β / sigma_max L β ≤ 2 * c / (3 * L^3)`, so the eigenbasis
       box half-width collapses to `0` relative to the lowest-mode Gaussian standard deviation
       at rate `O(L⁻³)` as `L → ∞`. -/
theorem eigenbasis_box_width_subgaussian_failure {L : ℕ} (hL : 2 ≤ L)
    {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    r_mode L c β / sigma_max L β = 2 * c / ((L : ℝ) * Real.sqrt (intLinkDof L : ℝ)) ∧
    r_mode L c β / sigma_max L β ≤ 2 * c / (3 * (L : ℝ) ^ 3) := by
  have hL1 : 0 < L - 1 := by omega
  have hNpos : 0 < intLinkDof L := by rw [intLinkDof_eq]; positivity
  have hNreal : (0 : ℝ) < (intLinkDof L : ℝ) := by exact_mod_cast hNpos
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hsqrt_split : Real.sqrt ((intLinkDof L : ℝ) * β) =
      Real.sqrt (intLinkDof L : ℝ) * Real.sqrt β := Real.sqrt_mul hNreal.le β
  have hratio : r_mode L c β / sigma_max L β = 2 * c / ((L : ℝ) * Real.sqrt (intLinkDof L : ℝ)) := by
    unfold r_mode sigma_max
    rw [hsqrt_split]
    have h1 : Real.sqrt (intLinkDof L : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNreal)
    have h2 : Real.sqrt β ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hβ)
    have h3 : (L : ℝ) ≠ 0 := ne_of_gt hLpos
    field_simp
  refine ⟨hratio, ?_⟩
  rw [hratio]
  have hNge : (3 * (L : ℝ) ^ 2) ^ 2 ≤ (intLinkDof L : ℝ) := by
    have hnat : 9 * L ^ 4 ≤ intLinkDof L := intLinkDof_ge hL
    have hcast : (9 * L ^ 4 : ℝ) ≤ (intLinkDof L : ℝ) := by exact_mod_cast hnat
    linarith [show (3 * (L : ℝ) ^ 2) ^ 2 = 9 * (L : ℝ) ^ 4 by ring]
  have hsqrt_ge : 3 * (L : ℝ) ^ 2 ≤ Real.sqrt (intLinkDof L : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 * (L : ℝ) ^ 2)]
    exact Real.sqrt_le_sqrt hNge
  have hden : 3 * (L : ℝ) ^ 3 ≤ (L : ℝ) * Real.sqrt (intLinkDof L : ℝ) := by
    have := mul_le_mul_of_nonneg_left hsqrt_ge hLpos.le
    linarith [show (L : ℝ) * (3 * (L : ℝ) ^ 2) = 3 * (L : ℝ) ^ 3 by ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden

/-- Exact 1D Dirichlet chain midpoint Green's function variance at `m = L / 2` with stiffness `β`:
    `midpointGreenVar L β = m * (L - m) / (L * β)`. -/
noncomputable def midpointGreenVar (L : ℕ) (β : ℝ) : ℝ :=
  ((L / 2 : ℕ) : ℝ) * ((L - L / 2 : ℕ) : ℝ) / ((L : ℝ) * β)

/-- Exact 1D Dirichlet tent function peaking at `m = L / 2` with `v 0 = 0`, `v L = 0`, `v m = 1`. -/
noncomputable def dirichletMidpointTent (L : ℕ) (t : Fin (L + 1)) : ℝ :=
  if t.val ≤ L / 2 then (t.val : ℝ) / ((L / 2 : ℕ) : ℝ)
  else ((L - t.val : ℕ) : ℝ) / ((L - L / 2 : ℕ) : ℝ)

/-- **Exact Variational Characterization & Obstruction 3 (`axial_chart_column_variance_obstruction`):**
    On a 1D Dirichlet chain of length `L ≥ 2` with stiffness `β > 0` (matching each vertical
    `(μ, 3)` column of `Box4 L`):
    1. **Exact Green's-function variational upper bound:** for every `v : Fin (L + 1) → ℝ` with
       `v 0 = 0` and `v L = 0`,
       `(v ⟨L / 2, _⟩)^2 ≤ midpointGreenVar L β * (β * ∑ j : Fin L, (v j.succ - v j.castSucc)^2)`.
    2. **Exact attainment by the midpoint tent:** `dirichletMidpointTent L` vanishes at `0` and `L`,
       equals `1` at `L / 2`, and achieves exact equality:
       `midpointGreenVar L β * (β * ∑ j : Fin L, (tent j.succ - tent j.castSucc)^2) = 1`.
    3. **Linear-in-`L` growth & northern-hemisphere chart breach:**
       `(2 / 9 : ℝ) * (L : ℝ) / β ≤ midpointGreenVar L β` for all `L ≥ 2` (and
       `midpointGreenVar (2 * k) β = (2 * k : ℝ) / (4 * β)` for even `L = 2 * k`), so
       whenever `(9 / 8 : ℝ) * β < (L : ℝ)` (or `β < (2 * k : ℝ)` for even `L = 2 * k`),
       the midpoint RMS fluctuation `√(midpointGreenVar L β)` strictly exceeds `1 / 2`,
       breaching the `r ≤ 1 / 2` northern-hemisphere chart domain! -/
theorem axial_chart_column_variance_obstruction {L : ℕ} (hL : 2 ≤ L)
    {β : ℝ} (hβ : 0 < β) :
    (∀ v : Fin (L + 1) → ℝ, v 0 = 0 → v ⟨L, Nat.lt_succ_self L⟩ = 0 →
      (v ⟨L / 2, by omega⟩) ^ 2 ≤
        midpointGreenVar L β * (β * ∑ j : Fin L, (v j.succ - v j.castSucc) ^ 2)) ∧
    (dirichletMidpointTent L 0 = 0 ∧
     dirichletMidpointTent L ⟨L, Nat.lt_succ_self L⟩ = 0 ∧
     dirichletMidpointTent L ⟨L / 2, by omega⟩ = 1 ∧
     midpointGreenVar L β *
       (β * ∑ j : Fin L, (dirichletMidpointTent L j.succ - dirichletMidpointTent L j.castSucc) ^ 2) = 1) ∧
    ((2 / 9 : ℝ) * (L : ℝ) / β ≤ midpointGreenVar L β) ∧
    ((9 / 8 : ℝ) * β < (L : ℝ) → (1 / 2 : ℝ) < Real.sqrt (midpointGreenVar L β)) := by
  set m := L / 2 with hm_def
  have hm_pos : 1 ≤ m := by omega
  have hLm_pos : 1 ≤ L - m := by omega
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hLm_rpos : (0 : ℝ) < ((L - m : ℕ) : ℝ) := by exact_mod_cast hLm_pos
  have hL_rpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hm_add : (m : ℝ) + ((L - m : ℕ) : ℝ) = (L : ℝ) := by
    have : m + (L - m) = L := by omega
    exact_mod_cast this
  -- Part 1: Variational upper bound for every Dirichlet chain `v`
  have hvar : ∀ v : Fin (L + 1) → ℝ, v 0 = 0 → v ⟨L, Nat.lt_succ_self L⟩ = 0 →
      (v ⟨m, by omega⟩) ^ 2 ≤
        midpointGreenVar L β * (β * ∑ j : Fin L, (v j.succ - v j.castSucc) ^ 2) := by
    intro v hv0 hvL
    -- Bottom half: `|v m| ≤ ∑_{j < m} |v(j+1) - v(j)|`, so `(v m)^2 ≤ m * ∑_{j < m} Δ_j^2`
    have hbot_tel := real_column_telescope_bot v hv0 ⟨m, by omega⟩
    have hbot_sq : (v ⟨m, by omega⟩) ^ 2 ≤
        (m : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < m),
          (v j.succ - v j.castSucc) ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hbot_tel 2
      rw [sq_abs] at h1
      have hcs := sq_sum_le_card_mul_sum_sq'
        (Finset.univ.filter (fun j : Fin L => j.val < m))
        (fun j => |v j.castSucc - v j.succ|)
      have hcard := card_filter_lt_val (⟨m, by omega⟩ : Fin (L + 1))
      dsimp only at hcard
      rw [hcard] at hcs
      have hrew : ∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < m),
          |v j.castSucc - v j.succ| ^ 2 =
          ∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < m),
            (v j.succ - v j.castSucc) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [sq_abs]; ring
      rw [hrew] at hcs
      exact h1.trans hcs
    -- Top half: `(v m)^2 ≤ (L - m) * ∑_{j ≥ m} Δ_j^2`
    have htop_tel := real_column_telescope_top v hvL ⟨m, by omega⟩
    have htop_sq : (v ⟨m, by omega⟩) ^ 2 ≤
        ((L - m : ℕ) : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin L => m ≤ j.val),
          (v j.succ - v j.castSucc) ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) htop_tel 2
      rw [sq_abs] at h1
      have hcs := sq_sum_le_card_mul_sum_sq'
        (Finset.univ.filter (fun j : Fin L => m ≤ j.val))
        (fun j => |v j.castSucc - v j.succ|)
      have hcard := card_filter_le_val (⟨m, by omega⟩ : Fin (L + 1))
      dsimp only at hcard
      rw [hcard] at hcs
      have hrew : ∑ j ∈ Finset.univ.filter (fun j : Fin L => m ≤ j.val),
          |v j.castSucc - v j.succ| ^ 2 =
          ∑ j ∈ Finset.univ.filter (fun j : Fin L => m ≤ j.val),
            (v j.succ - v j.castSucc) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [sq_abs]; ring
      rw [hrew] at hcs
      exact h1.trans hcs
    -- Split `∑ j : Fin L` into `j < m` and `m ≤ j`
    have hsplit :
        (∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < m), (v j.succ - v j.castSucc) ^ 2) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin L => m ≤ j.val), (v j.succ - v j.castSucc) ^ 2) =
        ∑ j : Fin L, (v j.succ - v j.castSucc) ^ 2 := by
      have hnot : Finset.univ.filter (fun j : Fin L => ¬ j.val < m) =
          Finset.univ.filter (fun j : Fin L => m ≤ j.val) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [← hnot]
      exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin L => j.val < m) _
    have hb_div : (v ⟨m, by omega⟩) ^ 2 / (m : ℝ) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < m), (v j.succ - v j.castSucc) ^ 2 :=
      (div_le_iff₀ hm_rpos).mpr (by linarith)
    have ht_div : (v ⟨m, by omega⟩) ^ 2 / ((L - m : ℕ) : ℝ) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin L => m ≤ j.val), (v j.succ - v j.castSucc) ^ 2 :=
      (div_le_iff₀ hLm_rpos).mpr (by linarith)
    have hcomb : (v ⟨m, by omega⟩) ^ 2 * ((L : ℝ) / ((m : ℝ) * ((L - m : ℕ) : ℝ))) ≤
        ∑ j : Fin L, (v j.succ - v j.castSucc) ^ 2 := by
      have hid : (v ⟨m, by omega⟩) ^ 2 / (m : ℝ) + (v ⟨m, by omega⟩) ^ 2 / ((L - m : ℕ) : ℝ) =
          (v ⟨m, by omega⟩) ^ 2 * ((L : ℝ) / ((m : ℝ) * ((L - m : ℕ) : ℝ))) := by
        have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_rpos
        have hLmne : ((L - m : ℕ) : ℝ) ≠ 0 := ne_of_gt hLm_rpos
        rw [← hm_add]; field_simp; ring
      linarith
    unfold midpointGreenVar
    have hcoeff : ((m : ℝ) * ((L - m : ℕ) : ℝ) / ((L : ℝ) * β)) *
        (β * ((v ⟨m, by omega⟩) ^ 2 * ((L : ℝ) / ((m : ℝ) * ((L - m : ℕ) : ℝ))))) =
        (v ⟨m, by omega⟩) ^ 2 := by
      have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_rpos
      have hLmne : ((L - m : ℕ) : ℝ) ≠ 0 := ne_of_gt hLm_rpos
      have hLne : (L : ℝ) ≠ 0 := ne_of_gt hL_rpos
      have hβne : β ≠ 0 := ne_of_gt hβ
      field_simp
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hcomb hβ.le)
      (show (0 : ℝ) ≤ (m : ℝ) * ((L - m : ℕ) : ℝ) / ((L : ℝ) * β) by positivity)
    linarith
  -- Part 2: Exact attainment by `dirichletMidpointTent L`
  have htent0 : dirichletMidpointTent L 0 = 0 := by
    simp [dirichletMidpointTent]
  have htentL : dirichletMidpointTent L ⟨L, Nat.lt_succ_self L⟩ = 0 := by
    have hnot : ¬ L ≤ L / 2 := by omega
    simp [dirichletMidpointTent, hnot]
  have htentm : dirichletMidpointTent L ⟨m, by omega⟩ = 1 := by
    simp only [dirichletMidpointTent, hm_def, le_refl, ite_true]
    exact div_self (ne_of_gt hm_rpos)
  have htent_energy :
      ∑ j : Fin L, (dirichletMidpointTent L j.succ - dirichletMidpointTent L j.castSucc) ^ 2 =
        (L : ℝ) / ((m : ℝ) * ((L - m : ℕ) : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin L => j.val < m)]
    have hbot_eq :
        ∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < m),
          (dirichletMidpointTent L j.succ - dirichletMidpointTent L j.castSucc) ^ 2 =
        1 / (m : ℝ) := by
      have hper : ∀ j ∈ Finset.univ.filter (fun j : Fin L => j.val < m),
          (dirichletMidpointTent L j.succ - dirichletMidpointTent L j.castSucc) ^ 2 =
            (1 / (m : ℝ)) ^ 2 := by
        intro j hj
        have hjm : j.val < m := (Finset.mem_filter.mp hj).2
        have h1 : j.succ.val ≤ L / 2 := by simp; omega
        have h2 : j.castSucc.val ≤ L / 2 := by simp; omega
        rw [dirichletMidpointTent, dirichletMidpointTent, if_pos h1, if_pos h2]
        simp only [← hm_def, Fin.val_succ, Fin.val_castSucc]
        push_cast
        have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_rpos
        field_simp
        ring
      rw [Finset.sum_congr rfl hper, Finset.sum_const]
      have hcard := card_filter_lt_val (⟨m, by omega⟩ : Fin (L + 1))
      dsimp only at hcard
      rw [hcard, nsmul_eq_mul]
      have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_rpos
      field_simp
    have htop_eq :
        ∑ j ∈ Finset.univ.filter (fun j : Fin L => ¬ j.val < m),
          (dirichletMidpointTent L j.succ - dirichletMidpointTent L j.castSucc) ^ 2 =
        1 / ((L - m : ℕ) : ℝ) := by
      have hper : ∀ j ∈ Finset.univ.filter (fun j : Fin L => ¬ j.val < m),
          (dirichletMidpointTent L j.succ - dirichletMidpointTent L j.castSucc) ^ 2 =
            (1 / ((L - m : ℕ) : ℝ)) ^ 2 := by
        intro j hj
        have hjm : m ≤ j.val := by
          have := (Finset.mem_filter.mp hj).2; omega
        have hjlt : j.val < L := j.isLt
        have h1 : ¬ j.succ.val ≤ L / 2 := by simp; omega
        by_cases heq : j.val = m
        · have h2 : j.castSucc.val ≤ L / 2 := by simp [heq, hm_def]
          rw [dirichletMidpointTent, dirichletMidpointTent, if_neg h1, if_pos h2]
          simp only [← hm_def, Fin.val_succ, Fin.val_castSucc, heq]
          have hsub : ((L - (m + 1) : ℕ) : ℝ) = ((L - m : ℕ) : ℝ) - 1 := by
            have : (L - (m + 1)) + 1 = L - m := by omega
            have hcast : ((L - (m + 1) : ℕ) : ℝ) + 1 = ((L - m : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          rw [hsub]
          have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_rpos
          have hLmne : ((L - m : ℕ) : ℝ) ≠ 0 := ne_of_gt hLm_rpos
          field_simp
          ring
        · have h2 : ¬ j.castSucc.val ≤ L / 2 := by simp; omega
          rw [dirichletMidpointTent, dirichletMidpointTent, if_neg h1, if_neg h2]
          simp only [← hm_def, Fin.val_succ, Fin.val_castSucc]
          have hsub : ((L - (j.val + 1) : ℕ) : ℝ) = ((L - j.val : ℕ) : ℝ) - 1 := by
            have : (L - (j.val + 1)) + 1 = L - j.val := by omega
            have hcast : ((L - (j.val + 1) : ℕ) : ℝ) + 1 = ((L - j.val : ℕ) : ℝ) := by
              exact_mod_cast this
            linarith
          rw [hsub]
          have hLmne : ((L - m : ℕ) : ℝ) ≠ 0 := ne_of_gt hLm_rpos
          field_simp
          ring
      rw [Finset.sum_congr rfl hper, Finset.sum_const]
      have hnot : Finset.univ.filter (fun j : Fin L => ¬ j.val < m) =
          Finset.univ.filter (fun j : Fin L => m ≤ j.val) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hnot]
      have hcard := card_filter_le_val (⟨m, by omega⟩ : Fin (L + 1))
      dsimp only at hcard
      rw [hcard, nsmul_eq_mul]
      have hLmne : ((L - m : ℕ) : ℝ) ≠ 0 := ne_of_gt hLm_rpos
      field_simp
    rw [hbot_eq, htop_eq]
    have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_rpos
    have hLmne : ((L - m : ℕ) : ℝ) ≠ 0 := ne_of_gt hLm_rpos
    rw [← hm_add]; field_simp; ring
  have htent_exact :
      midpointGreenVar L β *
        (β * ∑ j : Fin L, (dirichletMidpointTent L j.succ - dirichletMidpointTent L j.castSucc) ^ 2) = 1 := by
    rw [htent_energy]
    unfold midpointGreenVar
    rw [← hm_def]
    have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_rpos
    have hLmne : ((L - m : ℕ) : ℝ) ≠ 0 := ne_of_gt hLm_rpos
    have hLne : (L : ℝ) ≠ 0 := ne_of_gt hL_rpos
    have hβne : β ≠ 0 := ne_of_gt hβ
    field_simp
  -- Part 3: `(2 / 9) * L / β ≤ midpointGreenVar L β`
  have hlin_lb : (2 / 9 : ℝ) * (L : ℝ) / β ≤ midpointGreenVar L β := by
    unfold midpointGreenVar
    rw [← hm_def]
    have hnum : (2 / 9 : ℝ) * (L : ℝ) ^ 2 ≤ (m : ℝ) * ((L - m : ℕ) : ℝ) := by
      rcases Nat.even_or_odd L with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hm_eq : m = k := by omega
        have hLm_eq : L - m = k := by omega
        have hL_eq : (L : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (show L = 2 * k by omega)
        rw [hLm_eq, hm_eq, hL_eq]
        nlinarith [sq_nonneg (k : ℝ)]
      · have hk1 : 1 ≤ k := by omega
        have hm_eq : m = k := by omega
        have hLm_eq : L - m = k + 1 := by omega
        have hL_eq : (L : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
        have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        rw [hLm_eq, hm_eq, hL_eq]
        push_cast
        nlinarith
    have hdiv := div_le_div_of_nonneg_right hnum (show (0 : ℝ) ≤ (L : ℝ) * β by positivity)
    have hlhs : (2 / 9 : ℝ) * (L : ℝ) ^ 2 / ((L : ℝ) * β) = (2 / 9 : ℝ) * (L : ℝ) / β := by
      have hLne : (L : ℝ) ≠ 0 := ne_of_gt hL_rpos
      have hβne : β ≠ 0 := ne_of_gt hβ
      field_simp
    linarith
  -- Part 4: Breach of northern-hemisphere `r ≤ 1 / 2` chart domain when `L > (9 / 8) * β`
  have hbreach : (9 / 8 : ℝ) * β < (L : ℝ) → (1 / 2 : ℝ) < Real.sqrt (midpointGreenVar L β) := by
    intro hLgt
    have hgt : (1 / 4 : ℝ) < midpointGreenVar L β := by
      have h1 : (1 / 4 : ℝ) < (2 / 9 : ℝ) * (L : ℝ) / β := by
        rw [lt_div_iff₀ hβ]
        linarith
      exact lt_of_lt_of_le h1 hlin_lb
    have hhalf : (1 / 2 : ℝ) = Real.sqrt (1 / 4 : ℝ) := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hhalf]
    exact Real.sqrt_lt_sqrt (by norm_num) hgt
  exact ⟨hvar, ⟨htent0, htentL, htentm, htent_exact⟩, hlin_lb, hbreach⟩

/-- Exact even-`L` midpoint Green's function variance: `midpointGreenVar (2 * k) β = (2 * k) / (4 * β)`. -/
theorem midpointGreenVar_even (k : ℕ) (hk : 1 ≤ k) {β : ℝ} (hβ : 0 < β) :
    midpointGreenVar (2 * k) β = ((2 * k : ℕ) : ℝ) / (4 * β) := by
  unfold midpointGreenVar
  have h1 : 2 * k / 2 = k := Nat.mul_div_right k (by omega)
  have h2 : 2 * k - k = k := by omega
  rw [h1, h2]
  push_cast
  have hkne : (k : ℝ) ≠ 0 := by positivity
  have hβne : β ≠ 0 := ne_of_gt hβ
  field_simp
  ring

end AsymptoticObstructions

/-! ## Axiom Audits -/

#print axioms card_spatialBase
#print axioms intLinkCount_eq
#print axioms vertPlaqCount_eq
#print axioms spatialPlaqCount_eq
#print axioms vert_add_spatialPlaqCount
#print axioms one_dim_dirichlet_poincare_two_sided
#print axioms one_dim_dirichlet_poincare_sharp
#print axioms box4_global_nonlinear_coercivity_general_bdry
#print axioms box4_global_nonlinear_coercivity_flat_bdry
#print axioms box4_linearized_ym_spectral_gap
#print axioms box4_linearized_ym_spectral_gap_with_spatial
#print axioms box4_vert_plaq_quartic_approx
#print axioms box4_small_field_jacobian_osc
#print axioms boxVertHessian_isHermitian
#print axioms boxVertHessian_coercive
#print axioms box4_small_field_block_poincare_general_L
#print axioms box4_small_field_block_poincare_concrete
#print axioms holley_stroock_oscillation_blowup_as_L_grows
#print axioms holley_stroock_oscillation_blowup_log_af
#print axioms eigenbasis_box_width_subgaussian_failure
#print axioms axial_chart_column_variance_obstruction
#print axioms midpointGreenVar_even

end MathIR.YM.SU2GeneralLBlockAxialCoercivity

#print axioms MathIR.YM.SU2GeneralLBlockAxialCoercivity.temporal_columns_dirichlet_floor
