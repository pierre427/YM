/-
  NovemberBridge/FamilyOExponentialDecayBridge.lean
  Lean 4.32.0 | scope: exploratory_research

  Gap 3: Common Physical Exponential Decay on Actual `Family.O` Marked Slabs
         → Reflected First-Difference Decay → `WightmanGapCriterion` / `SelectedPhaseGram`
  =========================================================================================

  This module supplies the conditional Gap 3 operator-to-Wightman wiring in the 4D `SU(2)`
  Yang–Mills mass gap program (every `MassGap` conclusion below is conditional on the
  `RealPhysicalTransferGap` / `UniformPhysicalTransferGap` hypotheses; no gap is proved), connecting:
  - the bounded `Family.O` marked-slab operators and exact OS adjoints in
    `NovemberBridge.FamilyOMarkedSlabOperator` (`markedSlabOp`, `markedSlabOp_adjoint_eq`),
  - the spatial gauge-projection descent and `m`-fold physical transfer identification in
    `NovemberBridge.FamilyOSlabTransferProjection` (`spatialGaugeProj`,
    `markedSlabOp_descends_gaugeProj`, `unmarkedSlabOp_eq_complexify_physTransfer_pow`),
  - the real physical transfer operator `gaugeProjL2 ∘L transferOpL2` in
    `MathIR.YM.SU2PhysicalTransferOperatorTraceBridge`, and
  - the continuum Wightman mass-gap criterion in `NovemberBridge.WightmanGapCriterion` and
    `NovemberBridge.SelectedPhaseGram` (`hierarchy_massGap_iff`,
    `final_massGap_of_unselected_word_firstDiff`).

  ## Main Kernel-Checked Results

  1. **Section 1 — Coercivity-to-Contraction & Spectral-Gap-to-Exponential-Decay Transfer:**
     - `opNorm_le_of_pos_quadForm_bound`: elementary spectral-theorem-free adapter turning
       symmetric positive quadratic-form coercivity `0 ≤ ⟪w, T w⟫_ℝ ≤ C ‖w‖²` on a `T`-invariant
       subspace directly into `‖T v‖ ≤ C ‖v‖` (matching Gap 2's variance-dissipation output).
     - `ratio_le_exp_of_one_sub_gamma` & `ratio_le_exp_of_lat_mass_gap`: converts Gap 1/2's
       lattice gap `γ_lat ≥ M_* * a_step` or `m_lat ≥ M_* * a_step` into
       `r₁ / r₀ ≤ Real.exp (-(M_* * a_step))`.
     - `PhysicalTransferGapData.connected_matrix_element_exp_decay`: for ANY bounded operator
       `A` descending to `range P` (`P ∘L A = A`) and any `k : ℕ`:
       `‖⟪ψ₀, A^* (T_phys^k (A ψ₀))⟫_ℂ - (‖⟪ψ₀, A ψ₀⟫_ℂ‖² * r₀^k : ℂ)‖ ≤ ‖A ψ₀‖² * r₀^k * exp(-M_* * (k * a_step))`.
     - `PhysicalTransferGapData.normalizedSlabExpect_firstDiff_exp_decay`: common-rate
       exponential decay of reflected first differences
       `|F_A(k) - F_A(k + s)| ≤ (2 * ‖A ψ₀‖²) * exp(-M_* * (k * a_step))`,
       strictly independent of the word `A` in the physical decay rate `M_* > 0`.

  2. **Section 2 — Real-to-Complex Lift on `Lp ℝ 2 (sliceHaar (slabSpatialTorus l))` & Actual
     `Family.O` Marked Slabs:**
     - `RealPhysicalTransferGap`: real-Hilbert-space spectral-gap interface on
       `gaugeProjL2 (slabSpatialTorus l) ∘L transferOpL2 (slabSpatialTorus l) β`, with
       `RealPhysicalTransferGap.of_coercivity` accepting Gap 2's quadratic-form coercivity directly.
     - `RealPhysicalTransferGap.toComplex`: exact real-to-complex lift via `complexifySliceOp l`
       and `spatialGaugeProj_eq_complexify_gaugeProjL2` onto `Lp ℂ 2 (spatialPrior NovSUtwo l)`.
     - `familyO_markedSlab_connected_exp_decay`, `familyO_unmarkedSlabOp_connected_exp_decay`,
       `familyO_markedSlab_osAdjoint_connected_exp_decay`, and
       `familyO_markedSlab_firstDiff_exp_decay`: exact common-rate exponential decay for every
       `Family.O` marked-slab operator `markedSlabOp C N p d v o a m` (using
       `markedSlabOp_descends_gaugeProj`, `markedSlabOp_adjoint_eq`, and
       `unmarkedSlabOp_eq_complexify_physTransfer_pow`).

  3. **Section 3 — Continuum Limit Transfer & End-to-End Wiring into `WightmanGapCriterion`:**
     - `UniformPhysicalTransferGap`: explicit continuum-transfer interface pairing uniform
       lattice-level exponential first-difference decay at rate `M_* > 0` with convergence of
       finite-volume approximants to `unselectedWordGram S w (m * s)`.
     - `final_massGap_of_uniformPhysicalTransferGap` & `final_hasMassGap_of_uniformPhysicalTransferGap`:
       end-to-end kernel-checked bridge to `MassGap (YangMills.view F.action) M_*` via
       `SelectedPhaseGram.final_massGap_of_unselected_word_firstDiff`.
     - `hierarchy_massGap_of_uniformTransferGap` & `hierarchy_hasMassGap_of_uniformTransferGap`:
       end-to-end kernel-checked bridge to `MassGap T.theory M_*` on any reconstructed
       `YangMills.Hierarchy C` via `WightmanGapCriterion.hierarchy_massGap_iff`.

  ## Honest Scope — What This Module Does NOT Establish
  - **Uniform weak-coupling lattice spectral gap (Gaps 1–2):** `RealPhysicalTransferGap` and
    `UniformPhysicalTransferGap` carry the uniform physical-scale spectral gap
    `r₁ / r₀ ≤ exp(-M_* * a_N)` along the continuum trajectory `β(a_N) → ∞` as an explicit
    hypothesis; proving that nonperturbative estimate unconditionally for 4D `SU(2)` Yang–Mills
    remains open.
  - **Finite-volume-to-continuum exchange (`L → ∞, a → 0`):** passing the finite-volume periodic
    seam-ratio matrix elements (with `Family.O` marked slabs) to the infinite-volume vacuum
    diagonal `unselectedWordGram S w t` with uniform-in-`(N, L)` prefactor `‖A_w ψ₀‖²` is
    isolated as an explicit field of `UniformPhysicalTransferGap`, not proved here.
  - Makes no claim about `src/mlx2/` runtime code (`scope: "exploratory_research"`).
-/

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NovemberBridge.FamilyOSlabTransferProjection
import NovemberBridge.SelectedPhaseGram

set_option maxHeartbeats 1200000
set_option autoImplicit false

noncomputable section

namespace NovemberBridge

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology ComplexConjugate InnerProductSpace

-- ============================================================================
-- Section 1: Coercivity-to-Contraction & Abstract Transfer-Gap Exponential Decay
-- ============================================================================

section AbstractTransferGapDecay

/-- **Elementary Coercivity-to-Contraction Lemma (No Spectral Theorem Required):**
On any real inner product space `H_R`, if `T : H_R →L[ℝ] H_R` is symmetric, preserves a predicate
`W` closed under `T` and linear combinations, and satisfies `0 ≤ ⟪w, T w⟫_ℝ ≤ C * ‖w‖ ^ 2` for
every `w ∈ W` (`0 ≤ C`), then `‖T v‖ ≤ C * ‖v‖` for every `v ∈ W`.

Proof: apply the positive-semidefinite Cauchy–Schwarz inequality `⟪x, T y⟫² ≤ ⟪x, T x⟫ ⟪y, T y⟫`
to `x = T v ∈ W`, `y = v ∈ W`, giving `‖T v‖⁴ ≤ (C ‖T v‖²) (C ‖v‖²)`. -/
theorem opNorm_le_of_pos_quadForm_bound {H_R : Type*}
    [NormedAddCommGroup H_R] [InnerProductSpace ℝ H_R]
    (T : H_R →L[ℝ] H_R) (W : Submodule ℝ H_R)
    (hT_inv : ∀ w ∈ W, T w ∈ W)
    (hT_symm : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hT_nonneg : ∀ w ∈ W, 0 ≤ ⟪w, T w⟫_ℝ)
    (hT_le : ∀ w ∈ W, ⟪w, T w⟫_ℝ ≤ C * ‖w‖ ^ 2)
    {v : H_R} (hv : v ∈ W) :
    ‖T v‖ ≤ C * ‖v‖ := by
  have hcs : ∀ x ∈ W, ∀ y ∈ W, ⟪x, T y⟫_ℝ ^ 2 ≤ ⟪x, T x⟫_ℝ * ⟪y, T y⟫_ℝ := by
    intro x hx y hy
    by_cases hxx : ⟪x, T x⟫_ℝ = 0
    · have h0 : ⟪x, T y⟫_ℝ = 0 := by
        by_contra hne
        let t : ℝ := -(⟪y, T y⟫_ℝ + 1) / (2 * ⟪x, T y⟫_ℝ)
        have hmem : t • x + y ∈ W := W.add_mem (W.smul_mem t hx) hy
        have hq : 0 ≤ ⟪t • x + y, T (t • x + y)⟫_ℝ := hT_nonneg _ hmem
        have hexp : ⟪t • x + y, T (t • x + y)⟫_ℝ =
            t ^ 2 * ⟪x, T x⟫_ℝ + 2 * t * ⟪x, T y⟫_ℝ + ⟪y, T y⟫_ℝ := by
          simp only [map_add, map_smul, inner_add_left, inner_add_right,
            inner_smul_left, inner_smul_right, conj_trivial]
          have hsym : ⟪y, T x⟫_ℝ = ⟪x, T y⟫_ℝ := by rw [real_inner_comm, hT_symm]
          rw [hsym]; ring
        rw [hexp, hxx, mul_zero, zero_add] at hq
        have h2t : 2 * t * ⟪x, T y⟫_ℝ = -(⟪y, T y⟫_ℝ + 1) := by
          dsimp only [t]; field_simp [hne]
        linarith
      rw [h0, hxx]; norm_num
    · have hxx_pos : 0 < ⟪x, T x⟫_ℝ := lt_of_le_of_ne (hT_nonneg x hx) (Ne.symm hxx)
      let t : ℝ := -⟪x, T y⟫_ℝ / ⟪x, T x⟫_ℝ
      have hmem : t • x + y ∈ W := W.add_mem (W.smul_mem t hx) hy
      have hq : 0 ≤ ⟪t • x + y, T (t • x + y)⟫_ℝ := hT_nonneg _ hmem
      have hexp : ⟪t • x + y, T (t • x + y)⟫_ℝ =
          t ^ 2 * ⟪x, T x⟫_ℝ + 2 * t * ⟪x, T y⟫_ℝ + ⟪y, T y⟫_ℝ := by
        simp only [map_add, map_smul, inner_add_left, inner_add_right,
          inner_smul_left, inner_smul_right, conj_trivial]
        have hsym : ⟪y, T x⟫_ℝ = ⟪x, T y⟫_ℝ := by rw [real_inner_comm, hT_symm]
        rw [hsym]; ring
      rw [hexp] at hq
      have hmul : 0 ≤ ⟪x, T x⟫_ℝ * (t ^ 2 * ⟪x, T x⟫_ℝ + 2 * t * ⟪x, T y⟫_ℝ + ⟪y, T y⟫_ℝ) :=
        mul_nonneg hxx_pos.le hq
      have halg : ⟪x, T x⟫_ℝ * (t ^ 2 * ⟪x, T x⟫_ℝ + 2 * t * ⟪x, T y⟫_ℝ + ⟪y, T y⟫_ℝ) =
          ⟪x, T x⟫_ℝ * ⟪y, T y⟫_ℝ - ⟪x, T y⟫_ℝ ^ 2 := by
        dsimp only [t]; field_simp [hxx]; ring
      linarith
  have hTv : T v ∈ W := hT_inv v hv
  have hstep := hcs (T v) hTv v hv
  have hlhs : ⟪T v, T v⟫_ℝ = ‖T v‖ ^ 2 := real_inner_self_eq_norm_sq (T v)
  rw [hlhs] at hstep
  have h1 : ⟪T v, T (T v)⟫_ℝ ≤ C * ‖T v‖ ^ 2 := hT_le (T v) hTv
  have h2 : ⟪v, T v⟫_ℝ ≤ C * ‖v‖ ^ 2 := hT_le v hv
  have hbound : (‖T v‖ ^ 2) ^ 2 ≤ (C * ‖T v‖ ^ 2) * (C * ‖v‖ ^ 2) :=
    hstep.trans (mul_le_mul h1 h2 (hT_nonneg v hv) (by positivity))
  by_cases h0 : ‖T v‖ = 0
  · rw [h0]; positivity
  · have hsq_pos : 0 < ‖T v‖ ^ 2 := sq_pos_of_ne_zero h0
    have hsq_le : ‖T v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
      have : ‖T v‖ ^ 2 * ‖T v‖ ^ 2 ≤ ‖T v‖ ^ 2 * (C * ‖v‖) ^ 2 := by
        calc ‖T v‖ ^ 2 * ‖T v‖ ^ 2 = (‖T v‖ ^ 2) ^ 2 := by ring
          _ ≤ (C * ‖T v‖ ^ 2) * (C * ‖v‖ ^ 2) := hbound
          _ = ‖T v‖ ^ 2 * (C * ‖v‖) ^ 2 := by ring
      exact le_of_mul_le_mul_left this hsq_pos
    nlinarith [norm_nonneg (T v), mul_nonneg hC (norm_nonneg v)]

/-- Elementary Gap-2 adapter: from `γ_lat ≥ M_star * a_step` and `r₁ = (1 - γ_lat) * r₀`
(`0 < r₀`), we get `r₁ / r₀ ≤ Real.exp (-(M_star * a_step))`. -/
theorem ratio_le_exp_of_one_sub_gamma {r₀ γ_lat M_star a_step : ℝ}
    (hr₀ : 0 < r₀) (hγ : M_star * a_step ≤ γ_lat) :
    ((1 - γ_lat) * r₀) / r₀ ≤ Real.exp (-(M_star * a_step)) := by
  rw [mul_div_cancel_right₀ _ hr₀.ne']
  calc 1 - γ_lat ≤ 1 - M_star * a_step := by linarith
    _ = -(M_star * a_step) + 1 := by ring
    _ ≤ Real.exp (-(M_star * a_step)) := Real.add_one_le_exp _

/-- Elementary Gap-1/2 adapter: from a lattice mass gap `m_lat ≥ M_star * a_step` and
`r₁ / r₀ ≤ Real.exp (-m_lat)`, we get `r₁ / r₀ ≤ Real.exp (-(M_star * a_step))`. -/
theorem ratio_le_exp_of_lat_mass_gap {r₀ r₁ m_lat M_star a_step : ℝ}
    (hgap : r₁ / r₀ ≤ Real.exp (-m_lat)) (hm : M_star * a_step ≤ m_lat) :
    r₁ / r₀ ≤ Real.exp (-(M_star * a_step)) :=
  hgap.trans (Real.exp_le_exp.mpr (by linarith))

/-- **Abstract Physical Transfer-Operator Spectral Gap Data** on a complex Hilbert space `E`:
captures the orthogonal physical gauge projection `P`, the self-adjoint physical transfer operator
`T_phys = P ∘L T_phys ∘L P`, its normalized physical vacuum eigenvector `ψ₀` (`T_phys ψ₀ = r₀ • ψ₀`),
and the physical-scale spectral contraction `r₁ / r₀ ≤ exp(-M_* * a_step)` on `{ψ₀}⊥ ∩ range P`. -/
structure PhysicalTransferGapData (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] where
  P : E →L[ℂ] E
  T_phys : E →L[ℂ] E
  ψ₀ : E
  r₀ : ℝ
  r₁ : ℝ
  M_star : ℝ
  a_step : ℝ
  P_idem : P.comp P = P
  P_selfAdjoint : ∀ x y : E, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ
  T_left_P : P.comp T_phys = T_phys
  T_right_P : T_phys.comp P = T_phys
  T_selfAdjoint : ∀ x y : E, ⟪T_phys x, y⟫_ℂ = ⟪x, T_phys y⟫_ℂ
  ψ₀_norm : ‖ψ₀‖ = 1
  ψ₀_phys : P ψ₀ = ψ₀
  ψ₀_eigen : T_phys ψ₀ = (r₀ : ℂ) • ψ₀
  r₀_pos : 0 < r₀
  r₁_nonneg : 0 ≤ r₁
  M_star_pos : 0 < M_star
  a_step_pos : 0 < a_step
  ratio_le : r₁ / r₀ ≤ Real.exp (-(M_star * a_step))
  perp_contraction : ∀ v : E, P v = v → ⟪ψ₀, v⟫_ℂ = 0 → ‖T_phys v‖ ≤ r₁ * ‖v‖

namespace PhysicalTransferGapData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- `r₁ ≤ r₀ * exp(-M_* * a_step)`. -/
theorem r₁_le_r₀_mul_exp (G : PhysicalTransferGapData E) :
    G.r₁ ≤ G.r₀ * Real.exp (-(G.M_star * G.a_step)) := by
  have h := (div_le_iff₀ G.r₀_pos).mp G.ratio_le
  linarith

/-- `r₁ ^ k ≤ r₀ ^ k * exp(-M_* * (k * a_step))` for every `k : ℕ`. -/
theorem r₁_pow_le_r₀_pow_mul_exp (G : PhysicalTransferGapData E) (k : ℕ) :
    G.r₁ ^ k ≤ G.r₀ ^ k * Real.exp (-(G.M_star * ((k : ℝ) * G.a_step))) := by
  calc G.r₁ ^ k
      ≤ (G.r₀ * Real.exp (-(G.M_star * G.a_step))) ^ k :=
        pow_le_pow_left₀ G.r₁_nonneg G.r₁_le_r₀_mul_exp k
    _ = G.r₀ ^ k * (Real.exp (-(G.M_star * G.a_step))) ^ k := mul_pow _ _ _
    _ = G.r₀ ^ k * Real.exp ((k : ℝ) * -(G.M_star * G.a_step)) := by rw [← Real.exp_nat_mul]
    _ = G.r₀ ^ k * Real.exp (-(G.M_star * ((k : ℝ) * G.a_step))) := by congr 2; ring

/-- `T_phys ^ k` applied to the vacuum eigenvector `ψ₀` equals `(r₀ : ℂ) ^ k • ψ₀`. -/
theorem T_phys_pow_vacuum (G : PhysicalTransferGapData E) (k : ℕ) :
    (G.T_phys ^ k) G.ψ₀ = ((G.r₀ : ℂ) ^ k) • G.ψ₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, map_smul,
      G.ψ₀_eigen, smul_smul, pow_succ']
    ring_nf

/-- `{ψ₀}⊥ ∩ range P` is invariant under `T_phys ^ k` with exact geometric norm contraction
`‖(T_phys ^ k) v‖ ≤ r₁ ^ k * ‖v‖`. -/
theorem perp_invariant_pow (G : PhysicalTransferGapData E) {v : E}
    (hvP : G.P v = v) (hv0 : ⟪G.ψ₀, v⟫_ℂ = 0) (k : ℕ) :
    G.P ((G.T_phys ^ k) v) = (G.T_phys ^ k) v ∧
    ⟪G.ψ₀, (G.T_phys ^ k) v⟫_ℂ = 0 ∧
    ‖(G.T_phys ^ k) v‖ ≤ G.r₁ ^ k * ‖v‖ := by
  induction k with
  | zero =>
    simpa using And.intro hvP (And.intro hv0 (le_refl ‖v‖))
  | succ k ih =>
    rcases ih with ⟨hP, h0, hnorm⟩
    have hP' : G.P ((G.T_phys ^ (k + 1)) v) = (G.T_phys ^ (k + 1)) v := by
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      have := congrArg (fun f : E →L[ℂ] E => f ((G.T_phys ^ k) v)) G.T_left_P
      simpa [ContinuousLinearMap.comp_apply] using this
    have h0' : ⟪G.ψ₀, (G.T_phys ^ (k + 1)) v⟫_ℂ = 0 := by
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ← G.T_selfAdjoint, G.ψ₀_eigen, inner_smul_left, h0, mul_zero]
    have hnorm' : ‖(G.T_phys ^ (k + 1)) v‖ ≤ G.r₁ ^ (k + 1) * ‖v‖ := by
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      calc ‖G.T_phys ((G.T_phys ^ k) v)‖
          ≤ G.r₁ * ‖(G.T_phys ^ k) v‖ := G.perp_contraction _ hP h0
        _ ≤ G.r₁ * (G.r₁ ^ k * ‖v‖) := mul_le_mul_of_nonneg_left hnorm G.r₁_nonneg
        _ = G.r₁ ^ (k + 1) * ‖v‖ := by rw [pow_succ']; ring
    exact ⟨hP', h0', hnorm'⟩

/-- Vacuum-orthogonal projection of a physical vector `u`: `u_⊥ = u - ⟪ψ₀, u⟫_ℂ • ψ₀`. -/
def vacuumPerp (G : PhysicalTransferGapData E) (u : E) : E :=
  u - ⟪G.ψ₀, u⟫_ℂ • G.ψ₀

theorem vacuumPerp_phys (G : PhysicalTransferGapData E) {u : E} (hu : G.P u = u) :
    G.P (G.vacuumPerp u) = G.vacuumPerp u := by
  unfold vacuumPerp
  rw [map_sub, map_smul, hu, G.ψ₀_phys]

theorem vacuumPerp_ortho (G : PhysicalTransferGapData E) (u : E) :
    ⟪G.ψ₀, G.vacuumPerp u⟫_ℂ = 0 := by
  unfold vacuumPerp
  rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, G.ψ₀_norm]
  simp

/-- Exact Pythagorean norm decomposition `‖u‖² = ‖⟪ψ₀, u⟫_ℂ‖² + ‖vacuumPerp u‖²`. -/
theorem norm_sq_eq_vacuum_add_perp (G : PhysicalTransferGapData E) (u : E) :
    ‖u‖ ^ 2 = ‖⟪G.ψ₀, u⟫_ℂ‖ ^ 2 + ‖G.vacuumPerp u‖ ^ 2 := by
  have hsplit : u = ⟪G.ψ₀, u⟫_ℂ • G.ψ₀ + G.vacuumPerp u := by
    unfold vacuumPerp; abel
  have hortho : ⟪⟪G.ψ₀, u⟫_ℂ • G.ψ₀, G.vacuumPerp u⟫_ℂ = 0 := by
    rw [inner_smul_left, G.vacuumPerp_ortho, mul_zero]
  have hpyth : ‖⟪G.ψ₀, u⟫_ℂ • G.ψ₀ + G.vacuumPerp u‖ ^ 2 =
      ‖⟪G.ψ₀, u⟫_ℂ • G.ψ₀‖ ^ 2 + ‖G.vacuumPerp u‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), hortho, map_zero, mul_zero, add_zero]
  rw [← hsplit] at hpyth
  rw [hpyth, norm_smul, G.ψ₀_norm, mul_one]

theorem vacuumPerp_norm_sq_le (G : PhysicalTransferGapData E) (u : E) :
    ‖G.vacuumPerp u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  linarith [G.norm_sq_eq_vacuum_add_perp u, sq_nonneg ‖⟪G.ψ₀, u⟫_ℂ‖]

/-- **Exact Connected Matrix-Element Identity for Any Physical Vector `u` (`P u = u`):**
`⟪u, (T_phys ^ k) u⟫_ℂ = (‖⟪ψ₀, u⟫_ℂ‖² * r₀^k : ℂ) + ⟪u_⊥, (T_phys ^ k) u_⊥⟫_ℂ`. -/
theorem inner_T_phys_pow_eq_vacuum_add_perp (G : PhysicalTransferGapData E) {u : E}
    (hu : G.P u = u) (k : ℕ) :
    ⟪u, (G.T_phys ^ k) u⟫_ℂ =
      ((‖⟪G.ψ₀, u⟫_ℂ‖ ^ 2 * G.r₀ ^ k : ℝ) : ℂ) +
        ⟪G.vacuumPerp u, (G.T_phys ^ k) (G.vacuumPerp u)⟫_ℂ := by
  let c : ℂ := ⟪G.ψ₀, u⟫_ℂ
  let v : E := G.vacuumPerp u
  have hu_split : u = c • G.ψ₀ + v := by unfold v c vacuumPerp; abel
  have hvP : G.P v = v := G.vacuumPerp_phys hu
  have hv0 : ⟪G.ψ₀, v⟫_ℂ = 0 := G.vacuumPerp_ortho u
  have hv0_k : ⟪G.ψ₀, (G.T_phys ^ k) v⟫_ℂ = 0 := (G.perp_invariant_pow hvP hv0 k).2.1
  have hv0_sym : ⟪v, G.ψ₀⟫_ℂ = 0 := by rw [← inner_conj_symm, hv0, map_zero]
  have hTu : (G.T_phys ^ k) u = (c * (G.r₀ : ℂ) ^ k) • G.ψ₀ + (G.T_phys ^ k) v := by
    conv_lhs => rw [hu_split]
    rw [map_add, map_smul, G.T_phys_pow_vacuum k, smul_smul]
  conv_lhs => rw [hTu, hu_split]
  rw [inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    hv0_k, hv0_sym, mul_zero, mul_zero, add_zero, zero_add]
  have h1 : ⟪G.ψ₀, G.ψ₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, G.ψ₀_norm]; simp
  rw [h1, mul_one]
  congr 1
  have hcc : starRingEnd ℂ c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  calc starRingEnd ℂ c * (c * (G.r₀ : ℂ) ^ k)
      = (starRingEnd ℂ c * c) * (G.r₀ : ℂ) ^ k := by ring
    _ = ((‖c‖ ^ 2 : ℝ) : ℂ) * (G.r₀ : ℂ) ^ k := by rw [hcc]
    _ = ((‖c‖ ^ 2 * G.r₀ ^ k : ℝ) : ℂ) := by push_cast; ring

/-- **Core Spectral-Gap-to-Exponential-Decay Theorem (Vector Form):**
For any physical vector `u` (`P u = u`) and every `k : ℕ`:
`‖⟪u, (T_phys ^ k) u⟫_ℂ - (‖⟪ψ₀, u⟫_ℂ‖² * r₀^k : ℂ)‖ ≤ ‖u‖² * r₀^k * exp(-M_* * (k * a_step))`. -/
theorem connected_inner_exp_decay (G : PhysicalTransferGapData E) {u : E}
    (hu : G.P u = u) (k : ℕ) :
    ‖⟪u, (G.T_phys ^ k) u⟫_ℂ - ((‖⟪G.ψ₀, u⟫_ℂ‖ ^ 2 * G.r₀ ^ k : ℝ) : ℂ)‖ ≤
      ‖u‖ ^ 2 * G.r₀ ^ k * Real.exp (-(G.M_star * ((k : ℝ) * G.a_step))) := by
  rw [G.inner_T_phys_pow_eq_vacuum_add_perp hu k, add_sub_cancel_left]
  have hperp := (G.perp_invariant_pow (G.vacuumPerp_phys hu) (G.vacuumPerp_ortho u) k).2.2
  calc ‖⟪G.vacuumPerp u, (G.T_phys ^ k) (G.vacuumPerp u)⟫_ℂ‖
      ≤ ‖G.vacuumPerp u‖ * ‖(G.T_phys ^ k) (G.vacuumPerp u)‖ := norm_inner_le_norm _ _
    _ ≤ ‖G.vacuumPerp u‖ * (G.r₁ ^ k * ‖G.vacuumPerp u‖) :=
        mul_le_mul_of_nonneg_left hperp (norm_nonneg _)
    _ = ‖G.vacuumPerp u‖ ^ 2 * G.r₁ ^ k := by ring
    _ ≤ ‖u‖ ^ 2 * G.r₁ ^ k :=
        mul_le_mul_of_nonneg_right (G.vacuumPerp_norm_sq_le u) (pow_nonneg G.r₁_nonneg k)
    _ ≤ ‖u‖ ^ 2 * (G.r₀ ^ k * Real.exp (-(G.M_star * ((k : ℝ) * G.a_step)))) :=
        mul_le_mul_of_nonneg_left (G.r₁_pow_le_r₀_pow_mul_exp k) (sq_nonneg _)
    _ = ‖u‖ ^ 2 * G.r₀ ^ k * Real.exp (-(G.M_star * ((k : ℝ) * G.a_step))) := by ring

/-- **Core Spectral-Gap-to-Exponential-Decay Theorem (Operator Form):**
For ANY bounded operator `A : E →L[ℂ] E` descending to `range P` (`P ∘L A = A`) and any `k : ℕ`:
`‖⟪ψ₀, A^* ((T_phys ^ k) (A ψ₀))⟫_ℂ - (‖⟪ψ₀, A ψ₀⟫_ℂ‖² * r₀^k : ℂ)‖ ≤ ‖A ψ₀‖² * r₀^k * exp(-M_* * (k * a_step))`.
The decay rate `M_* > 0` is **strictly independent of `A`**; only `‖A ψ₀‖²` depends on `A`. -/
theorem connected_matrix_element_exp_decay (G : PhysicalTransferGapData E)
    (A : E →L[ℂ] E) (hPA : G.P.comp A = A) (k : ℕ) :
    ‖⟪G.ψ₀, A.adjoint ((G.T_phys ^ k) (A G.ψ₀))⟫_ℂ -
        ((‖⟪G.ψ₀, A G.ψ₀⟫_ℂ‖ ^ 2 * G.r₀ ^ k : ℝ) : ℂ)‖ ≤
      ‖A G.ψ₀‖ ^ 2 * G.r₀ ^ k * Real.exp (-(G.M_star * ((k : ℝ) * G.a_step))) := by
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hu : G.P (A G.ψ₀) = A G.ψ₀ := by
    have := congrArg (fun f : E →L[ℂ] E => f G.ψ₀) hPA
    simpa [ContinuousLinearMap.comp_apply] using this
  exact G.connected_inner_exp_decay hu k

/-- Normalized real reflected two-slab matrix element:
`F_A(k) := (⟪ψ₀, A^* (T_phys ^ k) A ψ₀⟫_ℂ).re / r₀ ^ k`. -/
def normalizedSlabExpect (G : PhysicalTransferGapData E) (A : E →L[ℂ] E) (k : ℕ) : ℝ :=
  (⟪G.ψ₀, A.adjoint ((G.T_phys ^ k) (A G.ψ₀))⟫_ℂ).re / G.r₀ ^ k

/-- Normalized connected reflected two-slab matrix element decays exponentially at common rate `M_*`:
`|F_A(k) - ‖⟪ψ₀, A ψ₀⟫_ℂ‖²| ≤ ‖A ψ₀‖² * exp(-M_* * (k * a_step))`. -/
theorem normalizedSlabExpect_connected_exp_decay (G : PhysicalTransferGapData E)
    (A : E →L[ℂ] E) (hPA : G.P.comp A = A) (k : ℕ) :
    |G.normalizedSlabExpect A k - ‖⟪G.ψ₀, A G.ψ₀⟫_ℂ‖ ^ 2| ≤
      ‖A G.ψ₀‖ ^ 2 * Real.exp (-(G.M_star * ((k : ℝ) * G.a_step))) := by
  have hrk_pos : 0 < G.r₀ ^ k := pow_pos G.r₀_pos k
  have hsub : G.normalizedSlabExpect A k - ‖⟪G.ψ₀, A G.ψ₀⟫_ℂ‖ ^ 2 =
      ((⟪G.ψ₀, A.adjoint ((G.T_phys ^ k) (A G.ψ₀))⟫_ℂ -
        ((‖⟪G.ψ₀, A G.ψ₀⟫_ℂ‖ ^ 2 * G.r₀ ^ k : ℝ) : ℂ)).re) / G.r₀ ^ k := by
    unfold normalizedSlabExpect
    simp only [Complex.sub_re, Complex.ofReal_re]
    field_simp [hrk_pos.ne']
  rw [hsub, abs_div, abs_of_pos hrk_pos, div_le_iff₀ hrk_pos]
  calc |(⟪G.ψ₀, A.adjoint ((G.T_phys ^ k) (A G.ψ₀))⟫_ℂ -
          ((‖⟪G.ψ₀, A G.ψ₀⟫_ℂ‖ ^ 2 * G.r₀ ^ k : ℝ) : ℂ)).re|
      ≤ ‖⟪G.ψ₀, A.adjoint ((G.T_phys ^ k) (A G.ψ₀))⟫_ℂ -
          ((‖⟪G.ψ₀, A G.ψ₀⟫_ℂ‖ ^ 2 * G.r₀ ^ k : ℝ) : ℂ)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖A G.ψ₀‖ ^ 2 * G.r₀ ^ k * Real.exp (-(G.M_star * ((k : ℝ) * G.a_step))) :=
        G.connected_matrix_element_exp_decay A hPA k
    _ = ‖A G.ψ₀‖ ^ 2 * Real.exp (-(G.M_star * ((k : ℝ) * G.a_step))) * G.r₀ ^ k := by ring

/-- **Reflected First-Difference Exponential Decay Inequality (Common Physical Rate `M_* > 0`):**
For ANY bounded operator `A` descending to `range P` (`P ∘L A = A`) and any `k s_steps : ℕ`:
`|F_A(k) - F_A(k + s_steps)| ≤ (2 * ‖A ψ₀‖²) * exp(-M_* * (k * a_step))`.
Upgrades the polynomial `O(t⁻³)` bound of `SelectedPhaseGram.allPhase_localWord_firstDiff_le_inv_cube`
to true exponential decay once the lattice spectral gap holds. -/
theorem normalizedSlabExpect_firstDiff_exp_decay (G : PhysicalTransferGapData E)
    (A : E →L[ℂ] E) (hPA : G.P.comp A = A) (k s_steps : ℕ) :
    |G.normalizedSlabExpect A k - G.normalizedSlabExpect A (k + s_steps)| ≤
      (2 * ‖A G.ψ₀‖ ^ 2) * Real.exp (-(G.M_star * ((k : ℝ) * G.a_step))) := by
  let v₀ : ℝ := ‖⟪G.ψ₀, A G.ψ₀⟫_ℂ‖ ^ 2
  have h1 := G.normalizedSlabExpect_connected_exp_decay A hPA k
  have h2 := G.normalizedSlabExpect_connected_exp_decay A hPA (k + s_steps)
  have hexp_mono : Real.exp (-(G.M_star * (((k + s_steps : ℕ) : ℝ) * G.a_step))) ≤
      Real.exp (-(G.M_star * ((k : ℝ) * G.a_step))) := by
    apply Real.exp_le_exp.mpr
    have hks : (k : ℝ) ≤ ((k + s_steps : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right k s_steps
    have hMa : 0 ≤ G.M_star * G.a_step := mul_nonneg G.M_star_pos.le G.a_step_pos.le
    nlinarith
  have htri : |G.normalizedSlabExpect A k - G.normalizedSlabExpect A (k + s_steps)| ≤
      |G.normalizedSlabExpect A k - v₀| + |G.normalizedSlabExpect A (k + s_steps) - v₀| := by
    have hrew : G.normalizedSlabExpect A k - G.normalizedSlabExpect A (k + s_steps) =
        (G.normalizedSlabExpect A k - v₀) - (G.normalizedSlabExpect A (k + s_steps) - v₀) := by ring
    rw [hrew]
    exact abs_sub _ _
  calc |G.normalizedSlabExpect A k - G.normalizedSlabExpect A (k + s_steps)|
      ≤ |G.normalizedSlabExpect A k - v₀| + |G.normalizedSlabExpect A (k + s_steps) - v₀| := htri
    _ ≤ ‖A G.ψ₀‖ ^ 2 * Real.exp (-(G.M_star * ((k : ℝ) * G.a_step))) +
        ‖A G.ψ₀‖ ^ 2 * Real.exp (-(G.M_star * (((k + s_steps : ℕ) : ℝ) * G.a_step))) :=
        add_le_add h1 h2
    _ ≤ ‖A G.ψ₀‖ ^ 2 * Real.exp (-(G.M_star * ((k : ℝ) * G.a_step))) +
        ‖A G.ψ₀‖ ^ 2 * Real.exp (-(G.M_star * ((k : ℝ) * G.a_step))) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hexp_mono (sq_nonneg _))
    _ = (2 * ‖A G.ψ₀‖ ^ 2) * Real.exp (-(G.M_star * ((k : ℝ) * G.a_step))) := by ring

end PhysicalTransferGapData

end AbstractTransferGapDecay

-- ============================================================================
-- Section 2: Real-to-Complex Lift & Exact `Family.O` Marked-Slab Decay
-- ============================================================================

section FamilyOMarkedSlabDecay

open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PhysicalTransferOperatorTrace

private lemma lpRe_coeFn {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ψ : Lp ℂ 2 μ) :
    (lpReCLM μ ψ : Ω → ℝ) =ᵐ[μ] fun x => ((ψ : Ω → ℂ) x).re :=
  Complex.reCLM.coeFn_compLpL ψ

private lemma lpIm_coeFn {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ψ : Lp ℂ 2 μ) :
    (lpImCLM μ ψ : Ω → ℝ) =ᵐ[μ] fun x => ((ψ : Ω → ℂ) x).im :=
  Complex.imCLM.coeFn_compLpL ψ

private lemma lpOfReal_coeFn {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Lp ℝ 2 μ) :
    (lpOfRealCLM μ f : Ω → ℂ) =ᵐ[μ] fun x => ((f : Ω → ℝ) x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL f

private lemma lp_norm_sq_eq_re_add_im {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ψ : Lp ℂ 2 μ) :
    ‖ψ‖ ^ 2 = ‖lpReCLM μ ψ‖ ^ 2 + ‖lpImCLM μ ψ‖ ^ 2 := by
  have hC : ‖ψ‖ ^ 2 = (⟪ψ, ψ⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) ψ).symm
  have hR : ‖lpReCLM μ ψ‖ ^ 2 = ⟪lpReCLM μ ψ, lpReCLM μ ψ⟫_ℝ :=
    (real_inner_self_eq_norm_sq _).symm
  have hI : ‖lpImCLM μ ψ‖ ^ 2 = ⟪lpImCLM μ ψ, lpImCLM μ ψ⟫_ℝ :=
    (real_inner_self_eq_norm_sq _).symm
  rw [hC, hR, hI, L2.inner_def, L2.inner_def, L2.inner_def]
  have hint_c : Integrable (fun x : Ω => ⟪(ψ : Ω → ℂ) x, (ψ : Ω → ℂ) x⟫_ℂ) μ :=
    L2.integrable_inner ψ ψ
  have hint_r : Integrable (fun x : Ω => ⟪(lpReCLM μ ψ : Ω → ℝ) x, (lpReCLM μ ψ : Ω → ℝ) x⟫_ℝ) μ :=
    L2.integrable_inner (lpReCLM μ ψ) (lpReCLM μ ψ)
  have hint_i : Integrable (fun x : Ω => ⟪(lpImCLM μ ψ : Ω → ℝ) x, (lpImCLM μ ψ : Ω → ℝ) x⟫_ℝ) μ :=
    L2.integrable_inner (lpImCLM μ ψ) (lpImCLM μ ψ)
  change Complex.reCLM (∫ x, ⟪(ψ : Ω → ℂ) x, (ψ : Ω → ℂ) x⟫_ℂ ∂μ) = _
  rw [← Complex.reCLM.integral_comp_comm hint_c, ← integral_add hint_r hint_i]
  refine integral_congr_ae ?_
  filter_upwards [lpRe_coeFn μ ψ, lpIm_coeFn μ ψ] with x hre him
  change (⟪(ψ : Ω → ℂ) x, (ψ : Ω → ℂ) x⟫_ℂ).re =
    ⟪(lpReCLM μ ψ : Ω → ℝ) x, (lpReCLM μ ψ : Ω → ℝ) x⟫_ℝ +
    ⟪(lpImCLM μ ψ : Ω → ℝ) x, (lpImCLM μ ψ : Ω → ℝ) x⟫_ℝ
  rw [hre, him]
  simp only [RCLike.inner_apply, conj_trivial, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma lpOfReal_norm_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Lp ℝ 2 μ) :
    ‖lpOfRealCLM μ f‖ = ‖f‖ := by
  have h1 : lpReCLM μ (lpOfRealCLM μ f) = f := by
    apply Lp.ext
    filter_upwards [lpRe_coeFn μ (lpOfRealCLM μ f), lpOfReal_coeFn μ f] with x h1 h2
    rw [h1, h2]; simp
  have h2 : lpImCLM μ (lpOfRealCLM μ f) = 0 := by
    apply Lp.ext
    filter_upwards [lpIm_coeFn μ (lpOfRealCLM μ f), lpOfReal_coeFn μ f,
      Lp.coeFn_zero ℝ 2 μ] with x h1 h2 h0
    rw [h1, h2, h0]; simp
  have hsq := lp_norm_sq_eq_re_add_im μ (lpOfRealCLM μ f)
  rw [h1, h2, norm_zero] at hsq
  nlinarith [norm_nonneg (lpOfRealCLM μ f), norm_nonneg f]

private lemma lp_inner_ofReal_left {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Lp ℝ 2 μ) (ψ : Lp ℂ 2 μ) :
    ⟪lpOfRealCLM μ f, ψ⟫_ℂ =
      (⟪f, lpReCLM μ ψ⟫_ℝ : ℂ) + Complex.I * (⟪f, lpImCLM μ ψ⟫_ℝ : ℂ) := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def]
  have hr : Integrable (fun x : Ω => ⟪(f : Ω → ℝ) x, (lpReCLM μ ψ : Ω → ℝ) x⟫_ℝ) μ :=
    L2.integrable_inner f (lpReCLM μ ψ)
  have hi : Integrable (fun x : Ω => ⟪(f : Ω → ℝ) x, (lpImCLM μ ψ : Ω → ℝ) x⟫_ℝ) μ :=
    L2.integrable_inner f (lpImCLM μ ψ)
  have hcr : ((∫ x, ⟪(f : Ω → ℝ) x, (lpReCLM μ ψ : Ω → ℝ) x⟫_ℝ ∂μ : ℝ) : ℂ) =
      ∫ x, ((⟪(f : Ω → ℝ) x, (lpReCLM μ ψ : Ω → ℝ) x⟫_ℝ : ℝ) : ℂ) ∂μ := by
    simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.integral_comp_comm hr).symm
  have hci : ((∫ x, ⟪(f : Ω → ℝ) x, (lpImCLM μ ψ : Ω → ℝ) x⟫_ℝ ∂μ : ℝ) : ℂ) =
      ∫ x, ((⟪(f : Ω → ℝ) x, (lpImCLM μ ψ : Ω → ℝ) x⟫_ℝ : ℝ) : ℂ) ∂μ := by
    simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.integral_comp_comm hi).symm
  rw [hcr, hci, ← integral_const_mul, ← integral_add]
  · refine integral_congr_ae ?_
    filter_upwards [lpOfReal_coeFn μ f, lpRe_coeFn μ ψ, lpIm_coeFn μ ψ] with x hof hre him
    rw [hof, hre, him]
    simp only [RCLike.inner_apply, conj_trivial, Complex.conj_ofReal]
    apply Complex.ext <;> simp
  · exact Complex.ofRealCLM.integrable_comp hr
  · exact (Complex.ofRealCLM.integrable_comp hi).const_mul Complex.I

private lemma lp_inner_eq_re_im {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (φ ψ : Lp ℂ 2 μ) :
    ⟪φ, ψ⟫_ℂ =
      ((⟪lpReCLM μ φ, lpReCLM μ ψ⟫_ℝ + ⟪lpImCLM μ φ, lpImCLM μ ψ⟫_ℝ : ℝ) : ℂ) +
      Complex.I * ((⟪lpReCLM μ φ, lpImCLM μ ψ⟫_ℝ - ⟪lpImCLM μ φ, lpReCLM μ ψ⟫_ℝ : ℝ) : ℂ) := by
  have hφ : φ = lpOfRealCLM μ (lpReCLM μ φ) + Complex.I • lpOfRealCLM μ (lpImCLM μ φ) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (lpOfRealCLM μ (lpReCLM μ φ))
        (Complex.I • lpOfRealCLM μ (lpImCLM μ φ)),
      Lp.coeFn_smul Complex.I (lpOfRealCLM μ (lpImCLM μ φ)),
      lpOfReal_coeFn μ (lpReCLM μ φ), lpOfReal_coeFn μ (lpImCLM μ φ),
      lpRe_coeFn μ φ, lpIm_coeFn μ φ] with x hadd hsmul hof1 hof2 hre him
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hof1, hof2, hre, him]
    apply Complex.ext <;> simp
  conv_lhs => rw [hφ]
  rw [inner_add_left, inner_smul_left, lp_inner_ofReal_left, lp_inner_ofReal_left]
  simp only [Complex.conj_I, Complex.ofReal_add, Complex.ofReal_sub]
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma complexifySliceOp_selfAdjoint (l : YM.Lattice.Side)
    (A : Lp ℝ 2 (sliceHaar (slabSpatialTorus l)) →L[ℝ] Lp ℝ 2 (sliceHaar (slabSpatialTorus l)))
    (hA : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (φ ψ : Lp ℂ 2 (spatialPrior NovSUtwo l)) :
    ⟪complexifySliceOp l A φ, ψ⟫_ℂ = ⟪φ, complexifySliceOp l A ψ⟫_ℂ := by
  rw [lp_inner_eq_re_im, lp_inner_eq_re_im]
  simp only [complexifySliceOp_re, complexifySliceOp_im]
  have hpull : ∀ (u : Lp ℝ 2 (sliceHaar (slabSpatialTorus l)))
      (v : Lp ℝ 2 (spatialPrior NovSUtwo l)),
      ⟪slicePullbackR l u, v⟫_ℝ = ⟪u, slicePushforwardR l v⟫_ℝ := by
    intro u v
    have hinv : slicePullbackR l (slicePushforwardR l v) = v := by
      apply Lp.ext
      have h1 : (slicePullbackR l (slicePushforwardR l v) : SpatialSliceConfig NovSUtwo l → ℝ) =ᵐ[spatialPrior NovSUtwo l]
          fun U => (slicePushforwardR l v : SpatialConfig (slabSpatialTorus l) → ℝ) (spatialSliceEquiv l U) :=
        Lp.coeFn_compMeasurePreserving (slicePushforwardR l v) (measurePreserving_spatialSliceEquiv l)
      have h2 : (fun U => (slicePushforwardR l v : SpatialConfig (slabSpatialTorus l) → ℝ) (spatialSliceEquiv l U)) =ᵐ[spatialPrior NovSUtwo l]
          fun U => (v : SpatialSliceConfig NovSUtwo l → ℝ) ((spatialSliceEquiv l).symm (spatialSliceEquiv l U)) :=
        (measurePreserving_spatialSliceEquiv l).quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_compMeasurePreserving v (measurePreserving_spatialSliceEquiv_symm l))
      filter_upwards [h1, h2] with U hu1 hu2
      rw [hu1, hu2, Homeomorph.symm_apply_apply]
    conv_lhs => rw [← hinv]
    exact (slicePullbackR l).inner_map_map u (slicePushforwardR l v)
  have hpush_r : ∀ (v : Lp ℝ 2 (spatialPrior NovSUtwo l))
      (u : Lp ℝ 2 (sliceHaar (slabSpatialTorus l))),
      ⟪v, slicePullbackR l u⟫_ℝ = ⟪slicePushforwardR l v, u⟫_ℝ := by
    intro v u
    rw [real_inner_comm, hpull, real_inner_comm]
  simp only [hpull, hpush_r, hA]

/-- **Real-Hilbert-Space Physical Transfer-Operator Spectral Gap Interface** on
`Lp ℝ 2 (sliceHaar (slabSpatialTorus l))`, matching the output of Gaps 1 & 2. -/
structure RealPhysicalTransferGap (l : YM.Lattice.Side) (β M_star a_step : ℝ) where
  ψ₀ : Lp ℝ 2 (sliceHaar (slabSpatialTorus l))
  r₀ : ℝ
  r₁ : ℝ
  ψ₀_norm : ‖ψ₀‖ = 1
  ψ₀_phys : gaugeProjL2 (slabSpatialTorus l) ψ₀ = ψ₀
  ψ₀_eigen : (gaugeProjL2 (slabSpatialTorus l) ∘L transferOpL2 (slabSpatialTorus l) β) ψ₀ = r₀ • ψ₀
  r₀_pos : 0 < r₀
  r₁_nonneg : 0 ≤ r₁
  M_star_pos : 0 < M_star
  a_step_pos : 0 < a_step
  ratio_le : r₁ / r₀ ≤ Real.exp (-(M_star * a_step))
  perp_contraction : ∀ v : Lp ℝ 2 (sliceHaar (slabSpatialTorus l)),
    gaugeProjL2 (slabSpatialTorus l) v = v → ⟪ψ₀, v⟫_ℝ = 0 →
    ‖(gaugeProjL2 (slabSpatialTorus l) ∘L transferOpL2 (slabSpatialTorus l) β) v‖ ≤ r₁ * ‖v‖

/-- Direct constructor from Gap 2's **quadratic-form coercivity / variance-dissipation bound**:
for `0 ≤ β`, if `T_phys := gaugeProjL2 ∘L transferOpL2 β` satisfies
`γ_lat * ‖v‖² ≤ ⟪v, v - (1 / r₀) • T_phys v⟫_ℝ` (equivalently `⟪v, T_phys v⟫_ℝ ≤ (1 - γ_lat) r₀ ‖v‖²`)
on `{ψ₀}⊥ ∩ range P_phys`, with `M_star * a_step ≤ γ_lat ≤ 1`, then `RealPhysicalTransferGap` holds! -/
def RealPhysicalTransferGap.of_coercivity {l : YM.Lattice.Side} {β M_star a_step γ_lat r₀ : ℝ}
    (hβ : 0 ≤ β) (hr₀ : 0 < r₀) (hM : 0 < M_star) (ha : 0 < a_step)
    (hγ_hi : γ_lat ≤ 1) (hγ_lo : M_star * a_step ≤ γ_lat)
    (ψ₀ : Lp ℝ 2 (sliceHaar (slabSpatialTorus l)))
    (hψ₀_norm : ‖ψ₀‖ = 1)
    (hψ₀_phys : gaugeProjL2 (slabSpatialTorus l) ψ₀ = ψ₀)
    (hψ₀_eigen : (gaugeProjL2 (slabSpatialTorus l) ∘L transferOpL2 (slabSpatialTorus l) β) ψ₀ = r₀ • ψ₀)
    (hcoerc : ∀ v : Lp ℝ 2 (sliceHaar (slabSpatialTorus l)),
      gaugeProjL2 (slabSpatialTorus l) v = v → ⟪ψ₀, v⟫_ℝ = 0 →
      γ_lat * ‖v‖ ^ 2 ≤
        ⟪v, v - (1 / r₀) • (gaugeProjL2 (slabSpatialTorus l) ∘L transferOpL2 (slabSpatialTorus l) β) v⟫_ℝ) :
    RealPhysicalTransferGap l β M_star a_step := by
  let S := slabSpatialTorus l
  let T_R := gaugeProjL2 S ∘L transferOpL2 S β
  have hT_symm : ∀ x y, ⟪T_R x, y⟫_ℝ = ⟪x, T_R y⟫_ℝ := by
    intro x y
    change ⟪gaugeProjL2 S (transferOpL2 S β x), y⟫_ℝ = ⟪x, gaugeProjL2 S (transferOpL2 S β y)⟫_ℝ
    rw [gaugeProjL2_selfAdjoint, transferOpL2_selfAdjoint]
    have hcomm := congrArg (fun f => f y) (transferOpL2_comm_gaugeProjL2 S β)
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun z => ⟪x, z⟫_ℝ) hcomm
  let W : Submodule ℝ (Lp ℝ 2 (sliceHaar S)) :=
    { carrier := {v | gaugeProjL2 S v = v ∧ ⟪ψ₀, v⟫_ℝ = 0}
      add_mem' := fun ha hb => ⟨by rw [map_add, ha.1, hb.1], by rw [inner_add_right, ha.2, hb.2, add_zero]⟩
      zero_mem' := ⟨map_zero _, inner_zero_right _⟩
      smul_mem' := fun c _ hx => ⟨by rw [map_smul, hx.1], by rw [inner_smul_right, hx.2, mul_zero]⟩ }
  have hW_inv : ∀ w ∈ W, T_R w ∈ W := by
    intro w hw
    refine ⟨?_, ?_⟩
    · have h1 := congrArg (fun f => f (transferOpL2 S β w)) (gaugeProjL2_idem S)
      simpa [T_R, ContinuousLinearMap.comp_apply] using h1
    · rw [← hT_symm, hψ₀_eigen, inner_smul_left, hw.2, mul_zero]
  have hT_nonneg : ∀ w ∈ W, 0 ≤ ⟪w, T_R w⟫_ℝ := by
    intro w hw
    change 0 ≤ ⟪w, gaugeProjL2 S (transferOpL2 S β w)⟫_ℝ
    rw [← gaugeProjL2_selfAdjoint, hw.1]
    exact transferOpL2_inner_nonneg S hβ w
  have hT_le : ∀ w ∈ W, ⟪w, T_R w⟫_ℝ ≤ ((1 - γ_lat) * r₀) * ‖w‖ ^ 2 := by
    intro w hw
    have hc := hcoerc w hw.1 hw.2
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at hc
    have hmul := mul_le_mul_of_nonneg_left hc hr₀.le
    have hinv : r₀ * (1 / r₀ * ⟪w, T_R w⟫_ℝ) = ⟪w, T_R w⟫_ℝ := by field_simp [hr₀.ne']
    nlinarith
  exact
    { ψ₀ := ψ₀
      r₀ := r₀
      r₁ := (1 - γ_lat) * r₀
      ψ₀_norm := hψ₀_norm
      ψ₀_phys := hψ₀_phys
      ψ₀_eigen := hψ₀_eigen
      r₀_pos := hr₀
      r₁_nonneg := mul_nonneg (by linarith) hr₀.le
      M_star_pos := hM
      a_step_pos := ha
      ratio_le := ratio_le_exp_of_one_sub_gamma hr₀ hγ_lo
      perp_contraction := fun v hvP hv0 =>
        opNorm_le_of_pos_quadForm_bound T_R W hW_inv hT_symm
          (mul_nonneg (by linarith) hr₀.le) hT_nonneg hT_le ⟨hvP, hv0⟩ }

/-- **Exact Real-to-Complex Lift of `RealPhysicalTransferGap`** onto
`Lp ℂ 2 (spatialPrior NovSUtwo l)` with `P = spatialGaugeProj NovSUtwo l` and
`T_phys = complexifySliceOp l (gaugeProjL2 (slabSpatialTorus l) ∘L transferOpL2 (slabSpatialTorus l) β)`. -/
def RealPhysicalTransferGap.toComplex {l : YM.Lattice.Side} {β M_star a_step : ℝ}
    (G : RealPhysicalTransferGap l β M_star a_step) :
    PhysicalTransferGapData (Lp ℂ 2 (spatialPrior NovSUtwo l)) := by
  let S := slabSpatialTorus l
  let T_R := gaugeProjL2 S ∘L transferOpL2 S β
  have hT_R_symm : ∀ x y, ⟪T_R x, y⟫_ℝ = ⟪x, T_R y⟫_ℝ := by
    intro x y
    change ⟪gaugeProjL2 S (transferOpL2 S β x), y⟫_ℝ = ⟪x, gaugeProjL2 S (transferOpL2 S β y)⟫_ℝ
    rw [gaugeProjL2_selfAdjoint, transferOpL2_selfAdjoint]
    have hcomm := congrArg (fun f => f y) (transferOpL2_comm_gaugeProjL2 S β)
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun z => ⟪x, z⟫_ℝ) hcomm
  have hpush_pull : ∀ f : Lp ℝ 2 (sliceHaar S),
      slicePushforwardR l (slicePullbackR l f) = f := by
    intro f
    apply Lp.ext
    have h1 : (slicePushforwardR l (slicePullbackR l f) : SpatialConfig S → ℝ) =ᵐ[sliceHaar S]
        fun U => (slicePullbackR l f : SpatialSliceConfig NovSUtwo l → ℝ) ((spatialSliceEquiv l).symm U) :=
      Lp.coeFn_compMeasurePreserving (slicePullbackR l f) (measurePreserving_spatialSliceEquiv_symm l)
    have h2 : (fun U => (slicePullbackR l f : SpatialSliceConfig NovSUtwo l → ℝ) ((spatialSliceEquiv l).symm U)) =ᵐ[sliceHaar S]
        fun U => (f : SpatialConfig S → ℝ) (spatialSliceEquiv l ((spatialSliceEquiv l).symm U)) :=
      (measurePreserving_spatialSliceEquiv_symm l).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving f (measurePreserving_spatialSliceEquiv l))
    filter_upwards [h1, h2] with U hu1 hu2
    rw [hu1, hu2, Homeomorph.apply_symm_apply]
  have hre_ofR : ∀ f : Lp ℝ 2 (spatialPrior NovSUtwo l),
      lpReCLM (spatialPrior NovSUtwo l) (lpOfRealCLM (spatialPrior NovSUtwo l) f) = f := by
    intro f
    apply Lp.ext
    filter_upwards [lpRe_coeFn (spatialPrior NovSUtwo l) (lpOfRealCLM (spatialPrior NovSUtwo l) f),
      lpOfReal_coeFn (spatialPrior NovSUtwo l) f] with U h1 h2
    rw [h1, h2]; simp
  have him_ofR : ∀ f : Lp ℝ 2 (spatialPrior NovSUtwo l),
      lpImCLM (spatialPrior NovSUtwo l) (lpOfRealCLM (spatialPrior NovSUtwo l) f) = 0 := by
    intro f
    apply Lp.ext
    filter_upwards [lpIm_coeFn (spatialPrior NovSUtwo l) (lpOfRealCLM (spatialPrior NovSUtwo l) f),
      lpOfReal_coeFn (spatialPrior NovSUtwo l) f,
      Lp.coeFn_zero ℝ 2 (spatialPrior NovSUtwo l)] with U h1 h2 h0
    rw [h1, h2, h0]; simp
  have hreal_smul : ∀ (r : ℝ) (f : Lp ℝ 2 (spatialPrior NovSUtwo l)),
      lpOfRealCLM (spatialPrior NovSUtwo l) (r • f) =
        (r : ℂ) • lpOfRealCLM (spatialPrior NovSUtwo l) f := by
    intro r f
    apply Lp.ext
    filter_upwards [lpOfReal_coeFn (spatialPrior NovSUtwo l) (r • f),
      Lp.coeFn_smul r f,
      Lp.coeFn_smul (r : ℂ) (lpOfRealCLM (spatialPrior NovSUtwo l) f),
      lpOfReal_coeFn (spatialPrior NovSUtwo l) f] with U h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.smul_apply, smul_eq_mul, h4]
    simp [Complex.ofReal_mul]
  let ψ₀_C : Lp ℂ 2 (spatialPrior NovSUtwo l) :=
    lpOfRealCLM (spatialPrior NovSUtwo l) (slicePullbackR l G.ψ₀)
  exact
    { P := spatialGaugeProj NovSUtwo l
      T_phys := complexifySliceOp l T_R
      ψ₀ := ψ₀_C
      r₀ := G.r₀
      r₁ := G.r₁
      M_star := M_star
      a_step := a_step
      P_idem := spatialGaugeProj_idem NovSUtwo l
      P_selfAdjoint := spatialGaugeProj_inner_selfAdjoint NovSUtwo l
      T_left_P := by
        rw [spatialGaugeProj_eq_complexify_gaugeProjL2 l, ← complexifySliceOp_comp]
        congr 1
        dsimp only [T_R]
        rw [← ContinuousLinearMap.comp_assoc, gaugeProjL2_idem]
      T_right_P := by
        rw [spatialGaugeProj_eq_complexify_gaugeProjL2 l, ← complexifySliceOp_comp]
        congr 1
        dsimp only [T_R]
        rw [ContinuousLinearMap.comp_assoc, transferOpL2_comm_gaugeProjL2,
          ← ContinuousLinearMap.comp_assoc, gaugeProjL2_idem]
      T_selfAdjoint := complexifySliceOp_selfAdjoint l T_R hT_R_symm
      ψ₀_norm := by
        dsimp only [ψ₀_C]
        rw [lpOfReal_norm_eq, (slicePullbackR l).norm_map, G.ψ₀_norm]
      ψ₀_phys := by
        rw [spatialGaugeProj_eq_complexify_gaugeProjL2 l]
        dsimp only [ψ₀_C]
        change lpOfRealCLM _ (slicePullbackR l (gaugeProjL2 S (slicePushforwardR l (lpReCLM _ (lpOfRealCLM _ (slicePullbackR l G.ψ₀)))))) +
          Complex.I • lpOfRealCLM _ (slicePullbackR l (gaugeProjL2 S (slicePushforwardR l (lpImCLM _ (lpOfRealCLM _ (slicePullbackR l G.ψ₀)))))) = _
        rw [hre_ofR, him_ofR, hpush_pull, G.ψ₀_phys, map_zero, map_zero, map_zero, map_zero,
          smul_zero, add_zero]
      ψ₀_eigen := by
        dsimp only [ψ₀_C]
        change lpOfRealCLM _ (slicePullbackR l (T_R (slicePushforwardR l (lpReCLM _ (lpOfRealCLM _ (slicePullbackR l G.ψ₀)))))) +
          Complex.I • lpOfRealCLM _ (slicePullbackR l (T_R (slicePushforwardR l (lpImCLM _ (lpOfRealCLM _ (slicePullbackR l G.ψ₀)))))) = _
        rw [hre_ofR, him_ofR, hpush_pull, G.ψ₀_eigen, map_smul, hreal_smul,
          map_zero, map_zero, map_zero, map_zero, smul_zero, add_zero]
      r₀_pos := G.r₀_pos
      r₁_nonneg := G.r₁_nonneg
      M_star_pos := G.M_star_pos
      a_step_pos := G.a_step_pos
      ratio_le := G.ratio_le
      perp_contraction := fun v hvP hv0 => by
        let vR : Lp ℝ 2 (sliceHaar S) := slicePushforwardR l (lpReCLM (spatialPrior NovSUtwo l) v)
        let vI : Lp ℝ 2 (sliceHaar S) := slicePushforwardR l (lpImCLM (spatialPrior NovSUtwo l) v)
        have hP_re : gaugeProjL2 S vR = vR := by
          have h := congrArg (fun x => slicePushforwardR l (lpReCLM (spatialPrior NovSUtwo l) x)) hvP
          rw [spatialGaugeProj_eq_complexify_gaugeProjL2 l, complexifySliceOp_re, hpush_pull] at h
          exact h
        have hP_im : gaugeProjL2 S vI = vI := by
          have h := congrArg (fun x => slicePushforwardR l (lpImCLM (spatialPrior NovSUtwo l) x)) hvP
          rw [spatialGaugeProj_eq_complexify_gaugeProjL2 l, complexifySliceOp_im, hpush_pull] at h
          exact h
        have hpull_inner : ∀ w : Lp ℝ 2 (spatialPrior NovSUtwo l),
            ⟪slicePullbackR l G.ψ₀, w⟫_ℝ = ⟪G.ψ₀, slicePushforwardR l w⟫_ℝ := by
          intro w
          have hinv : slicePullbackR l (slicePushforwardR l w) = w := by
            apply Lp.ext
            have h1 : (slicePullbackR l (slicePushforwardR l w) : SpatialSliceConfig NovSUtwo l → ℝ) =ᵐ[spatialPrior NovSUtwo l]
                fun U => (slicePushforwardR l w : SpatialConfig S → ℝ) (spatialSliceEquiv l U) :=
              Lp.coeFn_compMeasurePreserving (slicePushforwardR l w) (measurePreserving_spatialSliceEquiv l)
            have h2 : (fun U => (slicePushforwardR l w : SpatialConfig S → ℝ) (spatialSliceEquiv l U)) =ᵐ[spatialPrior NovSUtwo l]
                fun U => (w : SpatialSliceConfig NovSUtwo l → ℝ) ((spatialSliceEquiv l).symm (spatialSliceEquiv l U)) :=
              (measurePreserving_spatialSliceEquiv l).quasiMeasurePreserving.ae_eq_comp
                (Lp.coeFn_compMeasurePreserving w (measurePreserving_spatialSliceEquiv_symm l))
            filter_upwards [h1, h2] with U hu1 hu2
            rw [hu1, hu2, Homeomorph.symm_apply_apply]
          conv_lhs => rw [← hinv]
          exact (slicePullbackR l).inner_map_map G.ψ₀ (slicePushforwardR l w)
        have h0_re : ⟪G.ψ₀, vR⟫_ℝ = 0 := by
          have h := congrArg Complex.re hv0
          dsimp only [ψ₀_C] at h
          rw [lp_inner_ofReal_left] at h
          have hre0 : ⟪slicePullbackR l G.ψ₀, lpReCLM (spatialPrior NovSUtwo l) v⟫_ℝ = 0 := by
            simpa using h
          rwa [hpull_inner] at hre0
        have h0_im : ⟪G.ψ₀, vI⟫_ℝ = 0 := by
          have h := congrArg Complex.im hv0
          dsimp only [ψ₀_C] at h
          rw [lp_inner_ofReal_left] at h
          have him0 : ⟪slicePullbackR l G.ψ₀, lpImCLM (spatialPrior NovSUtwo l) v⟫_ℝ = 0 := by
            simpa using h
          rwa [hpull_inner] at him0
        have hbd_re : ‖T_R vR‖ ≤ G.r₁ * ‖vR‖ := G.perp_contraction vR hP_re h0_re
        have hbd_im : ‖T_R vI‖ ≤ G.r₁ * ‖vI‖ := G.perp_contraction vI hP_im h0_im
        have hsq_lhs : ‖complexifySliceOp l T_R v‖ ^ 2 = ‖T_R vR‖ ^ 2 + ‖T_R vI‖ ^ 2 := by
          rw [lp_norm_sq_eq_re_add_im, complexifySliceOp_re, complexifySliceOp_im,
            (slicePullbackR l).norm_map, (slicePullbackR l).norm_map]
        have hsq_v : ‖v‖ ^ 2 = ‖vR‖ ^ 2 + ‖vI‖ ^ 2 := by
          rw [lp_norm_sq_eq_re_add_im]
          dsimp only [vR, vI]
          rw [(slicePushforwardR l).norm_map, (slicePushforwardR l).norm_map]
        have hsq_le : ‖complexifySliceOp l T_R v‖ ^ 2 ≤ (G.r₁ * ‖v‖) ^ 2 := by
          rw [hsq_lhs, mul_pow, hsq_v, mul_add]
          have h1 : ‖T_R vR‖ ^ 2 ≤ G.r₁ ^ 2 * ‖vR‖ ^ 2 := by
            have := pow_le_pow_left₀ (norm_nonneg _) hbd_re 2
            rwa [mul_pow] at this
          have h2 : ‖T_R vI‖ ^ 2 ≤ G.r₁ ^ 2 * ‖vI‖ ^ 2 := by
            have := pow_le_pow_left₀ (norm_nonneg _) hbd_im 2
            rwa [mul_pow] at this
          linarith
        nlinarith [norm_nonneg (complexifySliceOp l T_R v),
          mul_nonneg G.r₁_nonneg (norm_nonneg v)] }

/-- **Headline `Family.O` Marked-Slab Exponential Decay (Complexified Physical Transfer):**
Given `G : RealPhysicalTransferGap (C.side N p) (C.beta N p) M_star a_step`, for ANY pinned
`Family.O` marked-slab operator `A := markedSlabOp C N p d v o a m` (on a seam-disjoint enclosing
window) and every `k : ℕ`, the connected reflected two-slab matrix element decays exponentially
at the **common physical rate `M_star > 0`** (independent of `d, v, o, a, m`). -/
theorem familyO_markedSlab_connected_exp_decay
    (C : YM.Family NovSUtwo) (hC : C.Makes)
    {N p d a m : ℕ} (hfit : C.ref d ≤ N) (v : C.label d)
    (o : YM.Lattice.Site (C.side N p))
    (hw : SeamDisjointWindow (C.side N p) a m)
    (he : WindowEnclosesSlab (C.side N p) a m o (stencilRadius (C.localSection d).stencil))
    {M_star a_step : ℝ}
    (G : RealPhysicalTransferGap (C.side N p) (C.beta N p) M_star a_step) (k : ℕ) :
    let A := markedSlabOp C N p d v o a m
    let GC := G.toComplex
    ‖⟪GC.ψ₀, A.adjoint ((GC.T_phys ^ k) (A GC.ψ₀))⟫_ℂ -
        ((‖⟪GC.ψ₀, A GC.ψ₀⟫_ℂ‖ ^ 2 * G.r₀ ^ k : ℝ) : ℂ)‖ ≤
      ‖A GC.ψ₀‖ ^ 2 * G.r₀ ^ k * Real.exp (-(M_star * ((k : ℝ) * a_step))) := by
  have hPA := (markedSlabOp_descends_gaugeProj C hC hfit v o hw he).1
  exact G.toComplex.connected_matrix_element_exp_decay (markedSlabOp C N p d v o a m) hPA k

/-- **Headline `Family.O` Marked-Slab Exponential Decay with Exact Oriented OS Adjoint:**
For ANY compact gauge group `g : YangMills.GaugeGroup`, rewrites `A.adjoint` literally to
`markedSlabOp C N p d (C.book.adj d YM.timeAxis v) (timeMirror o) (l - (a + m)) m`
via `markedSlabOp_adjoint_eq` whenever `G.P = spatialGaugeProj g.core (C.side N p)`. -/
theorem familyO_markedSlab_osAdjoint_connected_exp_decay
    {g : YangMills.GaugeGroup}
    (C : YM.Family g.core) (hC : C.Makes)
    {N p d a m : ℕ} (hfit : C.ref d ≤ N) (v : C.label d)
    (o : YM.Lattice.Site (C.side N p))
    (hw : SeamDisjointWindow (C.side N p) a m)
    (he : WindowEnclosesSlab (C.side N p) a m o (stencilRadius (C.localSection d).stencil))
    (G : PhysicalTransferGapData (Lp ℂ 2 (spatialPrior g.core (C.side N p))))
    (hGP : G.P = spatialGaugeProj g.core (C.side N p)) (k : ℕ) :
    let A := markedSlabOp C N p d v o a m
    let A_ref := markedSlabOp C N p d (C.book.adj d YM.timeAxis v)
      (YangMills.Wilson.timeMirror o) ((C.side N p).val - (a + m)) m
    ‖⟪G.ψ₀, A_ref ((G.T_phys ^ k) (A G.ψ₀))⟫_ℂ -
        ((‖⟪G.ψ₀, A G.ψ₀⟫_ℂ‖ ^ 2 * G.r₀ ^ k : ℝ) : ℂ)‖ ≤
      ‖A G.ψ₀‖ ^ 2 * G.r₀ ^ k * Real.exp (-(G.M_star * ((k : ℝ) * G.a_step))) := by
  dsimp only
  rw [← markedSlabOp_adjoint_eq C hC hfit v o hw he]
  have hPA : G.P.comp (markedSlabOp C N p d v o a m) = markedSlabOp C N p d v o a m := by
    rw [hGP]
    exact (markedSlabOp_descends_gaugeProj C hC hfit v o hw he).1
  exact G.connected_matrix_element_exp_decay (markedSlabOp C N p d v o a m) hPA k

/-- **Headline `Family.O` Marked-Slab Exponential Decay with Literal `unmarkedSlabOp`:**
Using `unmarkedSlabOp_eq_complexify_physTransfer_pow` (`l ≥ 3`, `SeamDisjointWindow l b k`),
replaces `GC.T_phys ^ k` by the actual native unmarked slab operator `unmarkedSlabOp NovSUtwo l b k β`,
with the exact Boltzmann normalization `r₀_slab := exp(-6 l³ β) * G.r₀`. -/
theorem familyO_unmarkedSlabOp_connected_exp_decay
    (C : YM.Family NovSUtwo) (hC : C.Makes)
    {N p d a m b k : ℕ} (hl : 3 ≤ (C.side N p).val)
    (hfit : C.ref d ≤ N) (v : C.label d)
    (o : YM.Lattice.Site (C.side N p))
    (hw : SeamDisjointWindow (C.side N p) a m)
    (he : WindowEnclosesSlab (C.side N p) a m o (stencilRadius (C.localSection d).stencil))
    (hwb : SeamDisjointWindow (C.side N p) b k)
    {M_star a_step : ℝ}
    (G : RealPhysicalTransferGap (C.side N p) (C.beta N p) M_star a_step) :
    let l := C.side N p
    let β := C.beta N p
    let c_norm := Real.exp (-(6 * (l.val : ℝ) ^ 3 * β))
    let A := markedSlabOp C N p d v o a m
    let GC := G.toComplex
    ‖⟪GC.ψ₀, A.adjoint (unmarkedSlabOp NovSUtwo l b k β (A GC.ψ₀))⟫_ℂ -
        ((‖⟪GC.ψ₀, A GC.ψ₀⟫_ℂ‖ ^ 2 * (c_norm * G.r₀) ^ k : ℝ) : ℂ)‖ ≤
      ‖A GC.ψ₀‖ ^ 2 * (c_norm * G.r₀) ^ k * Real.exp (-(M_star * ((k : ℝ) * a_step))) := by
  dsimp only
  let l := C.side N p
  let β := C.beta N p
  let c_norm := Real.exp (-(6 * (l.val : ℝ) ^ 3 * β))
  have hck : Real.exp (-(6 * (k : ℝ) * (l.val : ℝ) ^ 3 * β)) = c_norm ^ k := by
    dsimp only [c_norm]
    rw [← Real.exp_nat_mul]
    congr 1; ring
  have hpow_eq : unmarkedSlabOp NovSUtwo l b k β =
      ((c_norm ^ k : ℝ) : ℂ) • (G.toComplex.T_phys ^ k) := by
    rw [unmarkedSlabOp_eq_complexify_physTransfer_pow l hl b k hwb β, hck]
    congr 1
    change complexifySliceOp l (gaugeProjL2 (slabSpatialTorus l) ∘L
      (transferOpL2 (slabSpatialTorus l) β) ^ k) =
      (complexifySliceOp l (gaugeProjL2 (slabSpatialTorus l) ∘L
        transferOpL2 (slabSpatialTorus l) β)) ^ k
    rw [← complexifySliceOp_pow]
    congr 1
    have h1 := (gaugeProjL2_comp_transferOpL2_pow_eq_all_orders (slabSpatialTorus l) β k hwb.m_pos).2.1
    rw [h1]
    congr 1
    rw [transferOpL2_comm_gaugeProjL2, ← ContinuousLinearMap.comp_assoc, gaugeProjL2_idem]
  rw [hpow_eq, smul_apply, map_smul, inner_smul_right]
  have hmul : ((‖⟪G.toComplex.ψ₀, markedSlabOp C N p d v o a m G.toComplex.ψ₀⟫_ℂ‖ ^ 2 *
        (c_norm * G.r₀) ^ k : ℝ) : ℂ) =
      ((c_norm ^ k : ℝ) : ℂ) *
        ((‖⟪G.toComplex.ψ₀, markedSlabOp C N p d v o a m G.toComplex.ψ₀⟫_ℂ‖ ^ 2 * G.r₀ ^ k : ℝ) : ℂ) := by
    rw [mul_pow]; push_cast; ring
  rw [hmul, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (pow_pos (Real.exp_pos _) k)]
  have hbase := familyO_markedSlab_connected_exp_decay C hC hfit v o hw he G k
  calc c_norm ^ k * ‖⟪G.toComplex.ψ₀, (markedSlabOp C N p d v o a m).adjoint
          ((G.toComplex.T_phys ^ k) (markedSlabOp C N p d v o a m G.toComplex.ψ₀))⟫_ℂ -
        ((‖⟪G.toComplex.ψ₀, markedSlabOp C N p d v o a m G.toComplex.ψ₀⟫_ℂ‖ ^ 2 * G.r₀ ^ k : ℝ) : ℂ)‖
      ≤ c_norm ^ k * (‖markedSlabOp C N p d v o a m G.toComplex.ψ₀‖ ^ 2 * G.r₀ ^ k *
          Real.exp (-(M_star * ((k : ℝ) * a_step)))) :=
        mul_le_mul_of_nonneg_left hbase (pow_nonneg (Real.exp_pos _).le k)
    _ = ‖markedSlabOp C N p d v o a m G.toComplex.ψ₀‖ ^ 2 * (c_norm * G.r₀) ^ k *
          Real.exp (-(M_star * ((k : ℝ) * a_step))) := by
        rw [mul_pow]; ring

/-- **Headline `Family.O` Marked-Slab Reflected First-Difference Exponential Decay:**
For ANY pinned `Family.O` marked-slab operator `A := markedSlabOp C N p d v o a m` and any
`k s_steps : ℕ`, the normalized reflected first difference decays exponentially at the
**common physical rate `M_star > 0`**:
`|F_A(k) - F_A(k + s_steps)| ≤ (2 * ‖A ψ₀‖²) * exp(-M_star * (k * a_step))`. -/
theorem familyO_markedSlab_firstDiff_exp_decay
    (C : YM.Family NovSUtwo) (hC : C.Makes)
    {N p d a m : ℕ} (hfit : C.ref d ≤ N) (v : C.label d)
    (o : YM.Lattice.Site (C.side N p))
    (hw : SeamDisjointWindow (C.side N p) a m)
    (he : WindowEnclosesSlab (C.side N p) a m o (stencilRadius (C.localSection d).stencil))
    {M_star a_step : ℝ}
    (G : RealPhysicalTransferGap (C.side N p) (C.beta N p) M_star a_step)
    (k s_steps : ℕ) :
    let A := markedSlabOp C N p d v o a m
    |G.toComplex.normalizedSlabExpect A k - G.toComplex.normalizedSlabExpect A (k + s_steps)| ≤
      (2 * ‖A G.toComplex.ψ₀‖ ^ 2) * Real.exp (-(M_star * ((k : ℝ) * a_step))) := by
  have hPA := (markedSlabOp_descends_gaugeProj C hC hfit v o hw he).1
  exact G.toComplex.normalizedSlabExpect_firstDiff_exp_decay (markedSlabOp C N p d v o a m) hPA k s_steps

end FamilyOMarkedSlabDecay

-- ============================================================================
-- Section 3: Continuum Limit Transfer & End-to-End Wiring into `WightmanGapCriterion`
-- ============================================================================

section WightmanWiring

/-- **Uniform Physical Transfer-Gap Bridge Input for Pinned `YM.Spec.Final`:**
Isolates the exact continuum-limit transfer hypothesis linking the finite-volume `Family.O`
lattice first-difference exponential decay (Section 2, rate `M_star > 0` from Gaps 1–2) to
the unselected continuum reflected-word Gram `unselectedWordGram S w t` of `SelectedPhaseGram`.

For each future word `w`, `approx w n m` is intended to be the `n`-th finite-volume normalized
reflected two-slab expectation at physical time shift `m * s` (obtained from `normalizedSlabExpect` with
uniform lattice gap `r₁ / r₀ ≤ exp(-M_star * a_N)` and uniform prefactor `K_w`).
Caveat (alignment audit 2026-12-03): this structure does NOT tie `approx` to any lattice
operator; it is a free real array constrained only by `tendsto_gram` and
`uniform_firstDiff_exp` (e.g. `approx w n m := unselectedWordGram S w (m * s)` is admissible
whenever the continuum Gram itself decays). The lattice link is made only by callers such as
`unified_gaps_1_2_3_to_massGap`. -/
structure UniformPhysicalTransferGap {g : YM.Gauge} {C : YM.Family g}
    {p : YM.Extraction.Order} {S : YM.Table C.book}
    (F : YM.Spec.Final C p S) (M_star : ℝ) where
  s : ℝ≥0
  hs : 0 < s
  hM : 0 < M_star
  approx : YM.OS.Future C.book YM.timeAxis → ℕ → ℕ → ℝ
  tendsto_gram : ∀ (w : YM.OS.Future C.book YM.timeAxis) (m : ℕ),
    Tendsto (fun n => approx w n m) atTop (𝓝 (unselectedWordGram S w ((m : ℝ≥0) * s)))
  uniform_firstDiff_exp : ∀ w : YM.OS.Future C.book YM.timeAxis,
    ∃ K : ℝ, ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      approx w n (2 * k) - approx w n (2 * k + 1) ≤
        K * Real.exp (-(2 * (k : ℝ) * (s : ℝ) * M_star))

/-- **End-to-End Kernel-Checked Bridge to `MassGap (YangMills.view F.action) M_star`:**
Passes the uniform lattice exponential first-difference decay through the continuum limit
`approx w n m → unselectedWordGram S w (m * s)` and wires directly into
`SelectedPhaseGram.final_massGap_of_unselected_word_firstDiff`. -/
theorem final_massGap_of_uniformPhysicalTransferGap {g : YM.Gauge} {C : YM.Family g}
    {p : YM.Extraction.Order} {S : YM.Table C.book}
    (F : YM.Spec.Final C p S) {M_star : ℝ}
    (hGap : UniformPhysicalTransferGap F M_star) :
    MassGap (YangMills.view F.action) M_star := by
  refine final_massGap_of_unselected_word_firstDiff F hGap.hs hGap.hM fun w => ?_
  obtain ⟨K, hK⟩ := hGap.uniform_firstDiff_exp w
  refine ⟨K, (hK.mono fun k hk => ?_).frequently⟩
  have h1 : Tendsto (fun n => hGap.approx w n (2 * k)) atTop
      (𝓝 (unselectedWordGram S w (2 * (k : ℝ≥0) * hGap.s))) := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hGap.tendsto_gram w (2 * k)
  have h2 : Tendsto (fun n => hGap.approx w n (2 * k + 1)) atTop
      (𝓝 (unselectedWordGram S w ((2 * (k : ℝ≥0) + 1) * hGap.s))) := by
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      hGap.tendsto_gram w (2 * k + 1)
  exact le_of_tendsto (h1.sub h2) hk

/-- Corollary: `HasMassGap (YangMills.view F.action)` (the interface's Clay-form gap predicate),
conditional on the hypothesis structure `UniformPhysicalTransferGap F M_star`; not an
unconditional gap. -/
theorem final_hasMassGap_of_uniformPhysicalTransferGap {g : YM.Gauge} {C : YM.Family g}
    {p : YM.Extraction.Order} {S : YM.Table C.book}
    (F : YM.Spec.Final C p S) {M_star : ℝ}
    (hGap : UniformPhysicalTransferGap F M_star) :
    HasMassGap (YangMills.view F.action) :=
  ⟨M_star, hGap.hM, final_massGap_of_uniformPhysicalTransferGap F hGap⟩

/-- **Uniform Physical Transfer-Gap Bridge Input for `YangMills.Hierarchy C`:**
Direct interface into `WightmanGapCriterion.hierarchy_massGap_iff` for any reconstructed
November hierarchy `T : YangMills.Hierarchy C`. -/
structure UniformHierarchyTransferGap {g : YangMills.GaugeGroup} {C : YangMills.WilsonFamily g}
    (T : YangMills.Hierarchy C) (M_star : ℝ) where
  s : ℝ
  hs : 0 < s
  hM : 0 < M_star
  approx : List (T.labels.carrier × YangMills.TestFunction) → ℕ → ℕ → ℝ
  tendsto_laplace : ∀ (word : List (T.labels.carrier × YangMills.TestFunction))
      (m : ℕ),
    Tendsto (fun n => approx word n m) atTop
      (𝓝 (laplace T.theory (T.theory.fields.vector word).1 ((m : ℝ) * s)))
  uniform_firstDiff_exp :
    ∀ word : List (T.labels.carrier × YangMills.TestFunction),
      ∃ K : ℝ, ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
        approx word n (2 * k) - approx word n (2 * k + 1) ≤
          K * Real.exp (-(2 * (k : ℝ) * s * M_star))

/-- **End-to-End Kernel-Checked Bridge to `MassGap T.theory M_star` on `YangMills.Hierarchy`:**
Wires uniform lattice exponential first-difference decay directly into
`WightmanGapCriterion.hierarchy_massGap_iff`. -/
theorem hierarchy_massGap_of_uniformTransferGap {g : YangMills.GaugeGroup}
    {C : YangMills.WilsonFamily g} (T : YangMills.Hierarchy C) (hR : T.Reconstructed)
    {M_star : ℝ} (hGap : UniformHierarchyTransferGap T M_star) :
    MassGap T.theory M_star := by
  rw [hierarchy_massGap_iff T hR hGap.hs hGap.hM]
  intro word
  obtain ⟨K, hK⟩ := hGap.uniform_firstDiff_exp word
  refine ⟨K, hK.mono fun k hk => ?_⟩
  have h1 : Tendsto (fun n => hGap.approx word n (2 * k)) atTop
      (𝓝 (laplace T.theory (T.theory.fields.vector word).1 (2 * (k : ℝ) * hGap.s))) := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hGap.tendsto_laplace word (2 * k)
  have h2 : Tendsto (fun n => hGap.approx word n (2 * k + 1)) atTop
      (𝓝 (laplace T.theory (T.theory.fields.vector word).1 ((2 * (k : ℝ) + 1) * hGap.s))) := by
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      hGap.tendsto_laplace word (2 * k + 1)
  exact le_of_tendsto (h1.sub h2) hk

/-- Corollary: `HasMassGap T.theory` (the interface's Clay-form gap predicate), conditional on
the hypothesis structure `UniformHierarchyTransferGap T M_star` (whose `approx` is likewise a
free real array, not tied to a lattice operator); not an unconditional gap. -/
theorem hierarchy_hasMassGap_of_uniformTransferGap {g : YangMills.GaugeGroup}
    {C : YangMills.WilsonFamily g} (T : YangMills.Hierarchy C) (hR : T.Reconstructed)
    {M_star : ℝ} (hGap : UniformHierarchyTransferGap T M_star) :
    HasMassGap T.theory :=
  ⟨M_star, hGap.hM, hierarchy_massGap_of_uniformTransferGap T hR hGap⟩

end WightmanWiring

end NovemberBridge

end
