/-
  MathIR/YM/BalabanStage1BlockPropagator.lean
  -------------------------------------------
  Bałaban programme, Stage 1 (bridge round 2, 2026-12-02).  `leanprover/lean4:v4.32.0`, Mathlib.

  The linearised (free, Gaussian, quadratic) block propagator of Bałaban's renormalisation-group
  programme on the ACTUAL periodic lattice torus `X_N = (ℤ/(L·N)ℤ)^d`, uniform in the number of
  blocks `N`.  Objects (all concrete, nothing assumed):
  * `coordEquiv : ZMod N × Fin L ≃ ZMod (L*N)`, `(q, r) ↦ L q + r`; `siteEquiv`, `blk`
    (`B(x)_i = ⌊x_i / L⌋`), blocks of `L^d` sites;
  * `blockAvg : Matrix (Block d N) (Site d L N) ℝ`, `(Qφ)(y) = L^{-d} ∑_{x ∈ B_y} φ(x)`;
    `QtQ = Qᵀ Q` (`Qᵀ` is the adjoint for the standard inner products);
  * `negLap`, the nearest-neighbour `-Δ` as a matrix; `dirichlet φ = ∑_x ∑_i (φ(x+e_i)-φ(x))²`;
  * `balabanOp a = -Δ + a Q*Q`; `tdist`, the ℓ¹ circular distance on the torus.

  Main results (kernel-checked, axioms `propext, Classical.choice, Quot.sound` only):
  1. `block_poincare`: `∑_x (φ(x) − (Qφ)(B(x)))² ≤ L² ⟨φ,−Δφ⟩` for every `N`; zero-block-average
     form `block_poincare_of_blockAvg_zero`.  The constant `L²` is independent of `d` and `N`
     (one-block cube Poincaré `cube_poincare`, proved by tensorisation over directions from the
     1D path inequality `path_poincare`).
  2. `balabanOp_coercive`: `c(L,d,a) ‖φ‖² ≤ ⟨φ, Aφ⟩`, `c = coercConst d L a = min(1/L², a/L^d)`.
  3. `balabanOp_decay` / `balaban_stage1_block_propagator`: `A` is invertible and
     `|A⁻¹(x,y)| ≤ (2/c) e^{−η |x−y|₁}` with `η = decayRate d L a > 0` independent of `N`; proved by
     applying the existing kernel-checked `combes_thomas_propagator_decay`
     (`BalabanCombesThomasPropagatorAndSchurDetBridge`) to the actual operator, with the row-sum
     (hopping) bound `balabanOp_hopping` proved, not assumed.
  4. Gauge corollary (`feynmanForm_eq_sum_dirichlet`, `gaugeOp_quadForm`, `gaugeOp_coercive`,
     `gaugeOp_decay`, `balaban_stage1_gauge_4d`): for real 1-forms on links `(x, μ)` at the
     trivial background, the Feynman-gauge form `½∑F_{μν}² + ∑(δA)²` equals `∑_μ ⟨A_μ,−ΔA_μ⟩`
     (PROVED by double summation by parts, any `d`); hence the 1-form operator with the
     componentwise block average is block-diagonal and inherits 2–3, in particular for `d = 4`.
  5. `negLap_offdiag_card`, `negLap_4d_degree_eight`, `negLap_4d_not_degree_six`: each row of the
     `d`-dimensional torus Laplacian has exactly `2d` off-diagonal non-zeros (`L N ≥ 3`); for
     `d = 4` that is 8, so the hypothesis `hdeg` (`≤ 6`) of the existing corollary
     `combes_thomas_4d_block_spin_decay` is false for the 4D torus Laplacian.
     `negLap_not_coercive`: the bare `−Δ` has the constant zero mode, so its coercivity
     hypothesis also fails without the `a Q*Q` term.

  classification: derived_lemma (Category A infrastructure on actual lattice objects; the
  free-field core lemma of Bałaban's propagator papers, cited as CMP 95/96 (1984) — the exact
  statement numbers are NOT verified, see BALABAN_STAGE1_REPORT.md).  Classical.
  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - This is a FREE (Gaussian, quadratic) propagator statement at a single scale.  It is not UV
    stability, not a bound on any interacting effective action, not a mass gap, and says nothing
    about H1, H2 or the infrared problem.
  - No background field: the gauge corollary is at the trivial background `U ≡ 1` and in
    Feynman gauge; Bałaban's background-dependent propagators (axial/Landau gauge, constrained
    minimisers) are not touched.
  - The gauge averaging used in 4 is the componentwise SITE block average of each component
    `A_μ`; Bałaban's linear gauge averaging (averages of line integrals along `e_μ` inside a
    block) is a different operator and is not formalised here.
  - Single scale (`L`-blocks of the unit lattice); no composite `Q_k`, no scale-uniform
    constants, no random-walk expansion.  The constants are crude (`L²`, not `~L²/π²`).
  - 1-forms are indexed as `Site × Fin d` like `TorusEdge = TorusVert × Fin 4`, but no
    formal bridge to `periodicTorus4D` (Fin-coordinate vertices) is given.
  - Does NOT verify `src/mlx2/` inference runtime code (`scope: "mlx2_runtime"` is separate).
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Analysis.SpecialFunctions.Exponential
import MathIR.YM.BalabanCombesThomasPropagatorAndSchurDetBridge

set_option autoImplicit false

open scoped BigOperators Matrix
open Finset

namespace MathIR.YM.BalabanStage1BlockPropagator

section Generic

/-- Variance decomposition (Pythagoras): for any constant `c`,
`∑ (g - c)² = ∑ (g - mean g)² + n (mean g - c)²`. -/
theorem sum_sq_sub_const {β : Type*} [Fintype β] (g : β → ℝ) (c : ℝ)
    (hn : 0 < Fintype.card β) :
    ∑ b, (g b - c) ^ 2 =
      ∑ b, (g b - (∑ b', g b') / Fintype.card β) ^ 2 +
        (Fintype.card β : ℝ) * ((∑ b', g b') / Fintype.card β - c) ^ 2 := by
  set n : ℝ := (Fintype.card β : ℝ) with hn_def
  have hn0 : n ≠ 0 := by rw [hn_def]; exact_mod_cast hn.ne'
  set m := (∑ b', g b') / n with hm
  have hsum : ∑ b, (g b - m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hm]
    field_simp
    ring
  have hexp : ∀ b, (g b - c) ^ 2 = (g b - m) ^ 2 + 2 * (m - c) * (g b - m) + (m - c) ^ 2 :=
    fun b => by ring
  simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn_def]

/-- Corollary: the mean minimises the sum of squares. -/
theorem sum_sq_sub_mean_le {β : Type*} [Fintype β] (g : β → ℝ) (c : ℝ)
    (hn : 0 < Fintype.card β) :
    ∑ b, (g b - (∑ b', g b') / Fintype.card β) ^ 2 ≤ ∑ b, (g b - c) ^ 2 := by
  rw [sum_sq_sub_const g c hn]
  have : 0 ≤ (Fintype.card β : ℝ) * ((∑ b', g b') / Fintype.card β - c) ^ 2 := by positivity
  linarith

/-- At most one `s : Fin L` has `s.val = k + 1`. -/
theorem sum_ite_val_succ_le {L : ℕ} (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ s : Fin L, (if s.val = k + 1 then c else 0) ≤ c := by
  by_cases hk : k + 1 < L
  · rw [Fintype.sum_eq_single (⟨k + 1, hk⟩ : Fin L)]
    · simp
    · intro s hs
      have : s.val ≠ k + 1 := fun h => hs (Fin.ext h)
      simp [this]
  · have : ∀ s : Fin L, s.val ≠ k + 1 := fun s h => hk (h ▸ s.isLt)
    simp [this, hc]

end Generic

section PathPoincare

variable {L : ℕ}

/-- Dirichlet form of the open path `0 — 1 — ⋯ — (L-1)` (one block edge in one direction). -/
noncomputable def pathForm (h : Fin L → ℝ) : ℝ :=
  ∑ t : Fin L, ∑ s : Fin L, if s.val = t.val + 1 then (h s - h t) ^ 2 else 0

theorem pathForm_nonneg (h : Fin L → ℝ) : 0 ≤ pathForm h := by
  unfold pathForm
  refine Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun s _ => ?_
  split_ifs <;> positivity

/-- **1D Poincaré inequality on a path of `L` sites**, constant `L²`. -/
theorem path_poincare (hL : 0 < L) (h : Fin L → ℝ) :
    ∑ t : Fin L, (h t - (∑ t', h t') / L) ^ 2 ≤ (L : ℝ) ^ 2 * pathForm h := by
  have hcard : Fintype.card (Fin L) = L := Fintype.card_fin L
  have h1 := sum_sq_sub_mean_le h (h ⟨0, hL⟩) (by rw [hcard]; exact hL)
  rw [hcard] at h1
  refine le_trans h1 ?_
  -- extend `h` to `ℕ`
  set φ : ℕ → ℝ := fun k => if hk : k < L then h ⟨k, hk⟩ else 0 with hφ
  set ψ : ℕ → ℝ := fun k => if k + 1 < L then (φ (k + 1) - φ k) ^ 2 else 0 with hψ
  have hψ_nn : ∀ k, 0 ≤ ψ k := fun k => by simp only [hψ]; split_ifs <;> positivity
  have hrow : ∀ t : Fin L,
      (∑ s : Fin L, if s.val = t.val + 1 then (h s - h t) ^ 2 else 0) = ψ t.val := by
    intro t
    by_cases ht : t.val + 1 < L
    · rw [Fintype.sum_eq_single (⟨t.val + 1, ht⟩ : Fin L)]
      · simp [hψ, hφ, ht, t.isLt]
      · intro s hs
        have : s.val ≠ t.val + 1 := fun h' => hs (Fin.ext h')
        simp [this]
    · have : ∀ s : Fin L, s.val ≠ t.val + 1 := fun s h' => ht (h' ▸ s.isLt)
      simp [this, hψ, ht]
  have hP : pathForm h = ∑ k ∈ Finset.range L, ψ k := by
    unfold pathForm
    simp_rw [hrow]
    exact Fin.sum_univ_eq_sum_range ψ L
  have hpt : ∀ t : Fin L, (h t - h ⟨0, hL⟩) ^ 2 ≤ (L : ℝ) * pathForm h := by
    intro t
    have htel : h t - h ⟨0, hL⟩ = ∑ k ∈ Finset.range t.val, (φ (k + 1) - φ k) := by
      rw [Finset.sum_range_sub]
      simp [hφ, t.isLt, hL]
    rw [htel]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range t.val)
      (f := fun k => φ (k + 1) - φ k)
    rw [Finset.card_range] at hcs
    refine le_trans hcs ?_
    have hsub : ∑ k ∈ Finset.range t.val, (φ (k + 1) - φ k) ^ 2 ≤ ∑ k ∈ Finset.range L, ψ k := by
      calc ∑ k ∈ Finset.range t.val, (φ (k + 1) - φ k) ^ 2
          = ∑ k ∈ Finset.range t.val, ψ k := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have : k + 1 < L := by
              have := Finset.mem_range.mp hk; have := t.isLt; omega
            simp [hψ, this]
        _ ≤ ∑ k ∈ Finset.range L, ψ k :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_subset_range.mpr t.isLt.le) (fun k _ _ => hψ_nn k)
    rw [hP]
    have htL : (t.val : ℝ) ≤ L := by exact_mod_cast t.isLt.le
    have hS : 0 ≤ ∑ k ∈ Finset.range L, ψ k := Finset.sum_nonneg fun k _ => hψ_nn k
    calc (t.val : ℝ) * ∑ k ∈ Finset.range t.val, (φ (k + 1) - φ k) ^ 2
        ≤ (t.val : ℝ) * ∑ k ∈ Finset.range L, ψ k :=
          mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)
      _ ≤ (L : ℝ) * ∑ k ∈ Finset.range L, ψ k := mul_le_mul_of_nonneg_right htL hS
  calc ∑ t : Fin L, (h t - h ⟨0, hL⟩) ^ 2 ≤ ∑ _t : Fin L, (L : ℝ) * pathForm h :=
        Finset.sum_le_sum fun t _ => hpt t
    _ = (L : ℝ) ^ 2 * pathForm h := by
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]; ring

/-- Convexity of the path form under averaging (Cauchy–Schwarz on each bond). -/
theorem pathForm_avg_le {β : Type*} [Fintype β] (hn : 0 < Fintype.card β)
    (G : Fin L → β → ℝ) :
    (Fintype.card β : ℝ) * pathForm (fun t => (∑ b, G t b) / Fintype.card β) ≤
      ∑ b, pathForm (fun t => G t b) := by
  set n : ℝ := (Fintype.card β : ℝ) with hn_def
  have hn0 : 0 < n := by rw [hn_def]; exact_mod_cast hn
  unfold pathForm
  rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_le_sum fun s _ => ?_
  split_ifs with hst
  · have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset β))
      (f := fun b => G s b - G t b)
    rw [Finset.card_univ] at hcs
    have hdiff : (∑ b, G s b) / n - (∑ b, G t b) / n = (∑ b, (G s b - G t b)) / n := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hdiff, div_pow]
    rw [← hn_def] at hcs
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [hcs]
  · simp

end PathPoincare


section CubePoincare

variable {L : ℕ}

/-- Dirichlet form of the open cube `{0,…,L-1}^d` (nearest-neighbour bonds inside one block). -/
noncomputable def cubeForm (d : ℕ) (g : (Fin d → Fin L) → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ r : Fin d → Fin L, ∑ s : Fin L,
    if s.val = (r i).val + 1 then (g (Function.update r i s) - g r) ^ 2 else 0

theorem cubeForm_nonneg (d : ℕ) (g : (Fin d → Fin L) → ℝ) : 0 ≤ cubeForm d g := by
  unfold cubeForm
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => ?_
  split_ifs <;> positivity

/-- Reindex a sum over `Fin (d+1) → Fin L` as a double sum via `Fin.cons`. -/
theorem sum_cube_succ {d : ℕ} (F : (Fin (d + 1) → Fin L) → ℝ) :
    ∑ r, F r = ∑ t : Fin L, ∑ r' : Fin d → Fin L, F (Fin.cons t r') := by
  rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => Fin L)).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The `(d+1)`-cube form splits into the first-direction path forms plus the `d`-cube forms. -/
theorem cubeForm_succ (d : ℕ) (g : (Fin (d + 1) → Fin L) → ℝ) :
    cubeForm (d + 1) g =
      ∑ r' : Fin d → Fin L, pathForm (fun t => g (Fin.cons t r')) +
        ∑ t : Fin L, cubeForm d (fun r' => g (Fin.cons t r')) := by
  unfold cubeForm
  rw [Fin.sum_univ_succ]
  congr 1
  · rw [sum_cube_succ, Finset.sum_comm]
    unfold pathForm
    refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun t _ => ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Fin.cons_zero, Fin.update_cons_zero]
  · have hre : ∀ j : Fin d, (∑ r : Fin (d + 1) → Fin L, ∑ s : Fin L,
        if s.val = (r j.succ).val + 1 then
          (g (Function.update r j.succ s) - g r) ^ 2 else 0) =
        ∑ t : Fin L, ∑ r' : Fin d → Fin L, ∑ s : Fin L,
          if s.val = ((Fin.cons t r' : Fin (d + 1) → Fin L) j.succ).val + 1 then
            (g (Function.update (Fin.cons t r' : Fin (d + 1) → Fin L) j.succ s) -
              g (Fin.cons t r')) ^ 2 else 0 :=
      fun j => sum_cube_succ _
    rw [Finset.sum_congr rfl fun j _ => hre j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun r' _ => ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Fin.cons_succ, ← Fin.cons_update]

theorem card_cube (d : ℕ) : Fintype.card (Fin d → Fin L) = L ^ d := by
  simp

/-- **Block Poincaré inequality on one block `{0,…,L-1}^d`**, constant `L²`
(independent of `d`, by tensorisation). -/
theorem cube_poincare (hL : 0 < L) :
    ∀ (d : ℕ) (g : (Fin d → Fin L) → ℝ),
      ∑ r, (g r - (∑ r', g r') / (L : ℝ) ^ d) ^ 2 ≤ (L : ℝ) ^ 2 * cubeForm d g := by
  intro d
  induction d with
  | zero =>
    intro g
    have h0 : ∑ r : Fin 0 → Fin L, (g r - (∑ r', g r') / (L : ℝ) ^ 0) ^ 2 = 0 := by
      simp
    rw [h0]
    exact mul_nonneg (by positivity) (cubeForm_nonneg 0 g)
  | succ d ih =>
    intro g
    set G : Fin L → (Fin d → Fin L) → ℝ := fun t r' => g (Fin.cons t r') with hG
    have hcd : 0 < Fintype.card (Fin d → Fin L) := by rw [card_cube]; positivity
    have hcdR : ((Fintype.card (Fin d → Fin L) : ℕ) : ℝ) = (L : ℝ) ^ d := by
      rw [card_cube]; push_cast; ring
    set h : Fin L → ℝ := fun t => (∑ r', G t r') / (L : ℝ) ^ d with hh
    have hLd : (0 : ℝ) < (L : ℝ) ^ d := by positivity
    have hLR : (0 : ℝ) < L := by exact_mod_cast hL
    have hM : (∑ r', g r') / (L : ℝ) ^ (d + 1) = (∑ t, h t) / L := by
      rw [sum_cube_succ]
      simp only [hh, hG]
      rw [← Finset.sum_div, pow_succ]
      field_simp
    rw [hM, sum_cube_succ, cubeForm_succ]
    -- slice decomposition
    have hslice : ∀ t : Fin L,
        ∑ r', (G t r' - (∑ t', h t') / L) ^ 2 =
          ∑ r', (G t r' - h t) ^ 2 + (L : ℝ) ^ d * (h t - (∑ t', h t') / L) ^ 2 := by
      intro t
      rw [sum_sq_sub_const (G t) _ hcd, hcdR]
    have hsum1 : ∑ t : Fin L, ∑ r' : Fin d → Fin L, (g (Fin.cons t r') - (∑ t', h t') / L) ^ 2 =
        ∑ t, ∑ r', (G t r' - h t) ^ 2 +
          (L : ℝ) ^ d * ∑ t, (h t - (∑ t', h t') / L) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => hslice t
    rw [hsum1]
    -- slice Poincaré
    have hA : ∑ t, ∑ r', (G t r' - h t) ^ 2 ≤ (L : ℝ) ^ 2 * ∑ t, cubeForm d (G t) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun t _ => ih (G t)
    -- path Poincaré for the slice means, then convexity
    have hB1 : ∑ t, (h t - (∑ t', h t') / L) ^ 2 ≤ (L : ℝ) ^ 2 * pathForm h :=
      path_poincare hL h
    have hB2 : (L : ℝ) ^ d * pathForm h ≤ ∑ r', pathForm (fun t => G t r') := by
      have := pathForm_avg_le hcd G
      rw [hcdR] at this
      exact this
    have hB : (L : ℝ) ^ d * ∑ t, (h t - (∑ t', h t') / L) ^ 2 ≤
        (L : ℝ) ^ 2 * ∑ r', pathForm (fun t => G t r') := by
      calc (L : ℝ) ^ d * ∑ t, (h t - (∑ t', h t') / L) ^ 2
          ≤ (L : ℝ) ^ d * ((L : ℝ) ^ 2 * pathForm h) :=
            mul_le_mul_of_nonneg_left hB1 hLd.le
        _ = (L : ℝ) ^ 2 * ((L : ℝ) ^ d * pathForm h) := by ring
        _ ≤ (L : ℝ) ^ 2 * ∑ r', pathForm (fun t => G t r') :=
            mul_le_mul_of_nonneg_left hB2 (by positivity)
    have : (L : ℝ) ^ 2 * (∑ r', pathForm (fun t => g (Fin.cons t r')) +
        ∑ t, cubeForm d (fun r' => g (Fin.cons t r'))) =
        (L : ℝ) ^ 2 * ∑ t, cubeForm d (G t) + (L : ℝ) ^ 2 * ∑ r', pathForm (fun t => G t r') := by
      rw [hG]; ring
    rw [this]
    linarith

end CubePoincare

section Torus

variable (L N : ℕ) [NeZero L] [NeZero N]

/-- Coordinate decomposition `ZMod N × Fin L ≃ ZMod (L*N)`, `(q, r) ↦ L q + r`:
`q` is the block coordinate, `r` the position inside the block. -/
def coordEquiv : ZMod N × Fin L ≃ ZMod (L * N) where
  toFun p := ((L * p.1.val + p.2.val : ℕ) : ZMod (L * N))
  invFun x := (((x.val / L : ℕ) : ZMod N), ⟨x.val % L, Nat.mod_lt _ (NeZero.pos L)⟩)
  left_inv := by
    rintro ⟨q, r⟩
    have hL := NeZero.pos L
    have hq := ZMod.val_lt q
    have hr := r.isLt
    have hlt : L * q.val + r.val < L * N := by
      have : L * q.val + L ≤ L * N := by
        have := Nat.mul_le_mul_left L (Nat.succ_le_of_lt hq)
        simpa [Nat.mul_succ] using this
      omega
    have hval : (((L * q.val + r.val : ℕ) : ZMod (L * N))).val = L * q.val + r.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    simp only [hval]
    refine Prod.ext ?_ ?_
    · simp only
      rw [show (L * q.val + r.val) / L = q.val by
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt hr, zero_add]]
      exact ZMod.natCast_zmod_val q
    · ext
      simp only
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  right_inv := by
    intro x
    have hL := NeZero.pos L
    have hx := ZMod.val_lt x
    have hdiv : x.val / L < N := by
      rw [Nat.div_lt_iff_lt_mul hL]; exact lt_of_lt_of_eq hx (Nat.mul_comm L N)
    simp only
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv, Nat.div_add_mod]
    exact ZMod.natCast_zmod_val x

variable {L N}

theorem coordEquiv_apply (q : ZMod N) (r : Fin L) :
    coordEquiv L N (q, r) = ((L * q.val + r.val : ℕ) : ZMod (L * N)) := rfl

/-- Moving one step inside a block is the torus shift by `+1`. -/
theorem coordEquiv_succ (q : ZMod N) (r s : Fin L) (hs : s.val = r.val + 1) :
    coordEquiv L N (q, s) = coordEquiv L N (q, r) + 1 := by
  rw [coordEquiv_apply, coordEquiv_apply, hs]
  push_cast
  ring

variable (d : ℕ)

/-- The periodic fine torus `(ℤ/(L N)ℤ)^d`. -/
abbrev Site (d L N : ℕ) := Fin d → ZMod (L * N)
/-- The coarse torus of blocks `(ℤ/Nℤ)^d`. -/
abbrev Block (d N : ℕ) := Fin d → ZMod N
/-- Position inside a block, `{0,…,L-1}^d`. -/
abbrev Cell (d L : ℕ) := Fin d → Fin L

variable (L N)

/-- `Site ≃ Block × Cell`, coordinatewise `coordEquiv`. -/
def siteEquiv : Block d N × Cell d L ≃ Site d L N where
  toFun p i := coordEquiv L N (p.1 i, p.2 i)
  invFun x := (fun i => ((coordEquiv L N).symm (x i)).1, fun i => ((coordEquiv L N).symm (x i)).2)
  left_inv := by
    rintro ⟨q, r⟩
    simp
  right_inv := by
    intro x
    funext i
    simp

variable {L N d}

/-- The block containing a fine site (`⌊x_i / L⌋` coordinatewise). -/
def blk (x : Site d L N) : Block d N := ((siteEquiv L N d).symm x).1

@[simp] theorem blk_siteEquiv (q : Block d N) (r : Cell d L) :
    blk (siteEquiv L N d (q, r)) = q := by
  simp [blk]

/-- Unit vector `e_i` on the torus. -/
def unitVec (i : Fin d) : Site d L N := Pi.single i 1

/-- In-block step `r ↦ r + e_i` is the torus shift `x ↦ x + e_i`. -/
theorem siteEquiv_update (q : Block d N) (r : Cell d L) (i : Fin d) (s : Fin L)
    (hs : s.val = (r i).val + 1) :
    siteEquiv L N d (q, Function.update r i s) = siteEquiv L N d (q, r) + unitVec i := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [siteEquiv, Equiv.coe_fn_mk, Function.update_self, Pi.add_apply, unitVec,
      Pi.single_eq_same]
    exact coordEquiv_succ _ _ _ hs
  · simp [siteEquiv, Function.update_of_ne hj, unitVec, Pi.single_eq_of_ne hj]

/-- Every sum over the torus is a sum over blocks and in-block positions. -/
theorem sum_site (F : Site d L N → ℝ) :
    ∑ x, F x = ∑ q : Block d N, ∑ r : Cell d L, F (siteEquiv L N d (q, r)) := by
  rw [← (siteEquiv L N d).sum_comp, Fintype.sum_prod_type]

/-- Fibre sum over one block. -/
theorem sum_fiber (F : Site d L N → ℝ) (q : Block d N) :
    ∑ x, (if blk x = q then F x else 0) = ∑ r : Cell d L, F (siteEquiv L N d (q, r)) := by
  rw [sum_site]
  rw [Fintype.sum_eq_single q]
  · simp
  · intro q' hq'
    simp [hq']

omit [NeZero L] in
theorem card_cell : Fintype.card (Cell d L) = L ^ d := card_cube d

/-- **Bałaban's block-averaging operator** `(Qφ)(y) = L^{-d} ∑_{x ∈ B_y} φ(x)` as a matrix
from fine sites to blocks. -/
noncomputable def blockAvg : Matrix (Block d N) (Site d L N) ℝ :=
  fun y x => if blk x = y then 1 / (L : ℝ) ^ d else 0

theorem blockAvg_mulVec (f : Site d L N → ℝ) (q : Block d N) :
    (blockAvg (d := d) (L := L) (N := N)).mulVec f q =
      (∑ r : Cell d L, f (siteEquiv L N d (q, r))) / (L : ℝ) ^ d := by
  have : (blockAvg (d := d) (L := L) (N := N)).mulVec f q =
      ∑ x, (if blk x = q then (1 / (L : ℝ) ^ d) * f x else 0) := by
    simp only [Matrix.mulVec, dotProduct, blockAvg]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  rw [this, sum_fiber]
  rw [← Finset.mul_sum]
  ring

/-- Dirichlet form `⟨φ, -Δ φ⟩ = ∑_x ∑_i (φ(x+e_i) - φ(x))²` on the periodic torus. -/
noncomputable def dirichlet (f : Site d L N → ℝ) : ℝ :=
  ∑ x, ∑ i : Fin d, (f (x + unitVec i) - f x) ^ 2

theorem dirichlet_nonneg (f : Site d L N → ℝ) : 0 ≤ dirichlet f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The in-block bonds are a subset of all torus bonds. -/
theorem sum_cubeForm_le_dirichlet (f : Site d L N → ℝ) :
    ∑ q : Block d N, cubeForm d (fun r => f (siteEquiv L N d (q, r))) ≤ dirichlet f := by
  unfold cubeForm dirichlet
  rw [sum_site]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun r _ => ?_
  refine Finset.sum_le_sum fun i _ => ?_
  calc (∑ s : Fin L, if s.val = (r i).val + 1 then
        (f (siteEquiv L N d (q, Function.update r i s)) - f (siteEquiv L N d (q, r))) ^ 2
        else 0)
      = ∑ s : Fin L, if s.val = (r i).val + 1 then
        (f (siteEquiv L N d (q, r) + unitVec i) - f (siteEquiv L N d (q, r))) ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun s _ => ?_
        split_ifs with hs
        · rw [siteEquiv_update q r i s hs]
        · rfl
    _ ≤ (f (siteEquiv L N d (q, r) + unitVec i) - f (siteEquiv L N d (q, r))) ^ 2 :=
        sum_ite_val_succ_le _ (sq_nonneg _)

/-- **(1) Block Poincaré inequality on the torus `(ℤ/LNℤ)^d`:**
`∑_x (φ(x) - (Qφ)(B(x)))² ≤ L² ⟨φ, -Δφ⟩`, for every `N`. In particular, if `Qφ = 0`
then `‖φ‖² ≤ L² ⟨φ, -Δφ⟩`. -/
theorem block_poincare (f : Site d L N → ℝ) :
    ∑ x, (f x - (blockAvg (d := d) (L := L) (N := N)).mulVec f (blk x)) ^ 2 ≤
      (L : ℝ) ^ 2 * dirichlet f := by
  rw [sum_site]
  simp only [blk_siteEquiv, blockAvg_mulVec]
  have hL : 0 < L := NeZero.pos L
  calc ∑ q : Block d N, ∑ r : Cell d L, (f (siteEquiv L N d (q, r)) -
        (∑ r', f (siteEquiv L N d (q, r'))) / (L : ℝ) ^ d) ^ 2
      ≤ ∑ q : Block d N, (L : ℝ) ^ 2 * cubeForm d (fun r => f (siteEquiv L N d (q, r))) :=
        Finset.sum_le_sum fun q _ => cube_poincare hL d _
    _ = (L : ℝ) ^ 2 * ∑ q : Block d N, cubeForm d (fun r => f (siteEquiv L N d (q, r))) := by
        rw [Finset.mul_sum]
    _ ≤ (L : ℝ) ^ 2 * dirichlet f :=
        mul_le_mul_of_nonneg_left (sum_cubeForm_le_dirichlet f) (by positivity)

/-- Zero-block-average form of (1). -/
theorem block_poincare_of_blockAvg_zero (f : Site d L N → ℝ)
    (hQ : (blockAvg (d := d) (L := L) (N := N)).mulVec f = 0) :
    ∑ x, f x ^ 2 ≤ (L : ℝ) ^ 2 * dirichlet f := by
  have := block_poincare f
  simpa [hQ] using this

/-- Norm splitting: `‖φ‖² = ∑_x (φ - Qφ∘B)² + L^d ‖Qφ‖²`. -/
theorem norm_sq_split (f : Site d L N → ℝ) :
    ∑ x, f x ^ 2 =
      ∑ x, (f x - (blockAvg (d := d) (L := L) (N := N)).mulVec f (blk x)) ^ 2 +
        (L : ℝ) ^ d * ∑ y, ((blockAvg (d := d) (L := L) (N := N)).mulVec f y) ^ 2 := by
  have hcd : 0 < Fintype.card (Cell d L) := by
    rw [card_cell]; exact pow_pos (NeZero.pos L) d
  have hcdR : ((Fintype.card (Cell d L) : ℕ) : ℝ) = (L : ℝ) ^ d := by
    rw [card_cell]; push_cast; ring
  rw [sum_site, sum_site (fun x => (f x - _) ^ 2), Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [blk_siteEquiv, blockAvg_mulVec]
  have := sum_sq_sub_const (fun r => f (siteEquiv L N d (q, r))) 0 hcd
  rw [hcdR] at this
  simpa using this

end Torus

section Operator

variable {d L N : ℕ} [NeZero L] [NeZero N]

/-- The nearest-neighbour lattice Laplacian `-Δ` on the periodic torus, as a matrix:
`(-Δ)(x,y) = 2d·[y = x] - ∑_i ([y = x + e_i] + [y = x - e_i])`. -/
noncomputable def negLap : Matrix (Site d L N) (Site d L N) ℝ := fun x y =>
  (2 * d : ℝ) * (if y = x then 1 else 0) -
    ∑ i : Fin d, ((if y = x + unitVec i then 1 else 0) + (if y = x - unitVec i then 1 else 0))

/-- `Q*Q` as a matrix on fine sites. -/
noncomputable def QtQ : Matrix (Site d L N) (Site d L N) ℝ :=
  (blockAvg (d := d) (L := L) (N := N))ᵀ * blockAvg

/-- **Bałaban's linearised block operator** `A = -Δ + a Q*Q` on `(ℤ/LNℤ)^d`. -/
noncomputable def balabanOp (a : ℝ) : Matrix (Site d L N) (Site d L N) ℝ :=
  negLap + a • QtQ

theorem negLap_mulVec (f : Site d L N → ℝ) (x : Site d L N) :
    negLap.mulVec f x =
      (2 * d : ℝ) * f x - ∑ i : Fin d, (f (x + unitVec i) + f (x - unitVec i)) := by
  have key : ∀ y, negLap x y * f y =
      (2 * d : ℝ) * (if y = x then f y else 0) -
        ∑ i : Fin d, ((if y = x + unitVec i then f y else 0) +
          (if y = x - unitVec i then f y else 0)) := by
    intro y
    simp only [negLap]
    rw [sub_mul, Finset.sum_mul]
    congr 1
    · split_ifs <;> ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_congr rfl fun y _ => key y, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_comm]
  simp [Finset.sum_add_distrib]

/-- Translation invariance of torus sums. -/
theorem sum_add_shift (F : Site d L N → ℝ) (v : Site d L N) :
    ∑ x, F (x + v) = ∑ x, F x :=
  Equiv.sum_comp (Equiv.addRight v) F

/-- `⟨φ, -Δ φ⟩` equals the Dirichlet form. -/
theorem negLap_quadForm (f : Site d L N → ℝ) :
    ∑ x, f x * negLap.mulVec f x = dirichlet f := by
  have hper : ∀ i : Fin d,
      ∑ x, (f (x + unitVec i) - f x) ^ 2 =
        ∑ x, (2 * f x ^ 2 - f x * f (x + unitVec i) - f x * f (x - unitVec i)) := by
    intro i
    have h1 : ∑ x, f (x + unitVec i) ^ 2 = ∑ x, f x ^ 2 :=
      sum_add_shift (fun x => f x ^ 2) (unitVec i)
    have h2 : ∑ x, f x * f (x - unitVec i) = ∑ x, f (x + unitVec i) * f x := by
      rw [← sum_add_shift (fun x => f x * f (x - unitVec i)) (unitVec i)]
      simp
    have e1 : ∑ x, (f (x + unitVec i) - f x) ^ 2 =
        ∑ x, f (x + unitVec i) ^ 2 - 2 * ∑ x, f (x + unitVec i) * f x + ∑ x, f x ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    have e2 : ∑ x, (2 * f x ^ 2 - f x * f (x + unitVec i) - f x * f (x - unitVec i)) =
        2 * ∑ x, f x ^ 2 - ∑ x, f (x + unitVec i) * f x - ∑ x, f x * f (x - unitVec i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e1, e2, h1, h2]; ring
  unfold dirichlet
  rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => hper i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [negLap_mulVec, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub, Finset.mul_sum]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

/-- `⟨φ, Q*Q φ⟩ = ‖Qφ‖²`. -/
theorem blockAvg_quadForm (f : Site d L N → ℝ) :
    ∑ x, f x * (QtQ (d := d) (L := L) (N := N)).mulVec f x =
      ∑ y, ((blockAvg (d := d) (L := L) (N := N)).mulVec f y) ^ 2 := by
  unfold QtQ
  have := Matrix.dotProduct_mulVec f (blockAvg (d := d) (L := L) (N := N))ᵀ
    ((blockAvg (d := d) (L := L) (N := N)).mulVec f)
  rw [Matrix.vecMul_transpose] at this
  rw [← Matrix.mulVec_mulVec]
  simp only [dotProduct] at this
  rw [this]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- `⟨φ, Aφ⟩ = ⟨φ,-Δφ⟩ + a ‖Qφ‖²`. -/
theorem balabanOp_quadForm (a : ℝ) (f : Site d L N → ℝ) :
    ∑ x, f x * (balabanOp (d := d) (L := L) (N := N) a).mulVec f x =
      dirichlet f + a * ∑ y, ((blockAvg (d := d) (L := L) (N := N)).mulVec f y) ^ 2 := by
  rw [← negLap_quadForm, ← blockAvg_quadForm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [balabanOp, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- The `N`-independent coercivity constant `c(L,d,a) = min(1/L², a/L^d)`. -/
noncomputable def coercConst (d L : ℕ) (a : ℝ) : ℝ := min (1 / (L : ℝ) ^ 2) (a / (L : ℝ) ^ d)

omit [NeZero L] in
theorem coercConst_pos [NeZero L] {a : ℝ} (ha : 0 < a) : 0 < coercConst d L a := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  unfold coercConst
  exact lt_min (by positivity) (by positivity)

/-- **(2) Coercivity uniform in `N`:** `c(L,d,a) ‖φ‖² ≤ ⟨φ, Aφ⟩` for every `N ≥ 1`. -/
theorem balabanOp_coercive {a : ℝ} (ha : 0 < a) (f : Site d L N → ℝ) :
    coercConst d L a * ∑ x, f x ^ 2 ≤
      ∑ x, f x * (balabanOp (d := d) (L := L) (N := N) a).mulVec f x := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  rw [balabanOp_quadForm, norm_sq_split]
  set V := ∑ x, (f x - (blockAvg (d := d) (L := L) (N := N)).mulVec f (blk x)) ^ 2
  set S := ∑ y, ((blockAvg (d := d) (L := L) (N := N)).mulVec f y) ^ 2
  have hV : V ≤ (L : ℝ) ^ 2 * dirichlet f := block_poincare f
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD := dirichlet_nonneg f
  set c := coercConst d L a
  have hc0 : 0 ≤ c := (coercConst_pos ha).le
  have hc1 : c * (L : ℝ) ^ 2 ≤ 1 := by
    have : c ≤ 1 / (L : ℝ) ^ 2 := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at this; exact this
  have hc2 : c * (L : ℝ) ^ d ≤ a := by
    have : c ≤ a / (L : ℝ) ^ d := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; exact this
  calc c * (V + (L : ℝ) ^ d * S) = c * V + (c * (L : ℝ) ^ d) * S := by ring
    _ ≤ c * ((L : ℝ) ^ 2 * dirichlet f) + a * S := by
        gcongr
    _ = (c * (L : ℝ) ^ 2) * dirichlet f + a * S := by ring
    _ ≤ 1 * dirichlet f + a * S := by gcongr
    _ = dirichlet f + a * S := by ring

end Operator

section Decay

open MathIR.YM.BalabanCombesThomasPropagatorAndSchurDet

variable {d L N : ℕ} [NeZero L] [NeZero N]

omit [NeZero L] [NeZero N] in
theorem negLap_symm (x y : Site d L N) : negLap x y = negLap y x := by
  unfold negLap
  have h0 : (y = x) ↔ (x = y) := eq_comm
  congr 1
  · simp only [h0]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (y = x + unitVec i) ↔ (x = y - unitVec i) :=
      ⟨fun h => by rw [h]; abel, fun h => by rw [h]; abel⟩
    have h2 : (y = x - unitVec i) ↔ (x = y + unitVec i) :=
      ⟨fun h => by rw [h]; abel, fun h => by rw [h]; abel⟩
    simp only [h1, h2]
    ring

theorem QtQ_apply (x y : Site d L N) :
    QtQ (d := d) (L := L) (N := N) x y =
      if blk y = blk x then (1 / (L : ℝ) ^ d) ^ 2 else 0 := by
  unfold QtQ
  rw [Matrix.mul_apply]
  rw [Fintype.sum_eq_single (blk x)]
  · simp only [Matrix.transpose_apply, blockAvg, if_true]
    split_ifs <;> ring
  · intro z hz
    simp only [Matrix.transpose_apply, blockAvg]
    rw [if_neg (Ne.symm hz)]; ring

theorem QtQ_nonneg (x y : Site d L N) :
    0 ≤ QtQ (d := d) (L := L) (N := N) x y := by
  rw [QtQ_apply]; split_ifs <;> positivity

theorem balabanOp_apply (a : ℝ) (x y : Site d L N) :
    balabanOp (d := d) (L := L) (N := N) a x y =
      negLap x y + a * QtQ (d := d) (L := L) (N := N) x y := by
  simp [balabanOp]

/-- `A` is symmetric. -/
theorem balabanOp_symm (a : ℝ) (x y : Site d L N) :
    balabanOp (d := d) (L := L) (N := N) a x y = balabanOp a y x := by
  rw [balabanOp_apply, balabanOp_apply, negLap_symm, QtQ_apply, QtQ_apply]
  have : (blk y = blk x) ↔ (blk x = blk y) := eq_comm
  simp only [this]

/-! ### The torus distance -/

/-- Circular distance on `ZMod n`. -/
def cdist {n : ℕ} (a b : ZMod n) : ℕ := (a - b).valMinAbs.natAbs

theorem cdist_self {n : ℕ} (a : ZMod n) : cdist a a = 0 := by simp [cdist]

theorem cdist_comm {n : ℕ} (a b : ZMod n) : cdist a b = cdist b a := by
  unfold cdist
  rw [← ZMod.natAbs_valMinAbs_neg, neg_sub]

theorem cdist_triangle {n : ℕ} (a b c : ZMod n) : cdist a c ≤ cdist a b + cdist b c := by
  unfold cdist
  have : a - c = (a - b) + (b - c) := by abel
  rw [this]
  exact le_trans (ZMod.natAbs_valMinAbs_add_le _ _) (Int.natAbs_add_le _ _)

theorem natAbs_valMinAbs_le_val {n : ℕ} [NeZero n] (x : ZMod n) :
    x.valMinAbs.natAbs ≤ x.val := by
  have hx := ZMod.val_lt x
  rw [ZMod.valMinAbs_def_pos]
  split_ifs with h
  · omega
  · omega

theorem cdist_add_one_le {n : ℕ} [NeZero n] (a : ZMod n) : cdist a (a + 1) ≤ 1 := by
  unfold cdist
  rw [show a - (a + 1) = -1 by ring, ZMod.natAbs_valMinAbs_neg]
  refine le_trans (natAbs_valMinAbs_le_val _) ?_
  rw [ZMod.val_one_eq_one_mod]; exact Nat.mod_le _ _

theorem cdist_sub_one_le {n : ℕ} [NeZero n] (a : ZMod n) : cdist a (a - 1) ≤ 1 := by
  unfold cdist
  rw [show a - (a - 1) = 1 by ring]
  refine le_trans (natAbs_valMinAbs_le_val _) ?_
  rw [ZMod.val_one_eq_one_mod]; exact Nat.mod_le _ _

/-- ℓ¹ circular distance on the fine torus `(ℤ/LNℤ)^d`. -/
noncomputable def tdist (x y : Site d L N) : ℝ := ∑ i, (cdist (x i) (y i) : ℝ)

omit [NeZero L] [NeZero N] in
theorem tdist_self (x : Site d L N) : tdist x x = 0 := by simp [tdist, cdist_self]

omit [NeZero L] [NeZero N] in
theorem tdist_comm (x y : Site d L N) : tdist x y = tdist y x := by
  simp only [tdist, cdist_comm (x _)]

omit [NeZero L] [NeZero N] in
theorem tdist_triangle (x y z : Site d L N) : tdist x z ≤ tdist x y + tdist y z := by
  unfold tdist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  exact_mod_cast cdist_triangle (x i) (y i) (z i)

omit [NeZero L] [NeZero N] in
theorem abs_tdist_sub_le (x y z : Site d L N) : |tdist x z - tdist y z| ≤ tdist x y := by
  rw [abs_le]
  have h1 := tdist_triangle x y z
  have h2 := tdist_triangle y x z
  rw [tdist_comm y x] at h2
  constructor <;> linarith

omit [NeZero L] [NeZero N] in
theorem tdist_nonneg (x y : Site d L N) : 0 ≤ tdist x y :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem tdist_add_unitVec_le (x : Site d L N) (i : Fin d) : tdist x (x + unitVec i) ≤ 1 := by
  unfold tdist
  rw [Fintype.sum_eq_single i]
  · simp only [Pi.add_apply, unitVec, Pi.single_eq_same]
    exact_mod_cast cdist_add_one_le (x i)
  · intro j hj
    simp [unitVec, Pi.single_eq_of_ne hj, cdist_self]

theorem tdist_sub_unitVec_le (x : Site d L N) (i : Fin d) : tdist x (x - unitVec i) ≤ 1 := by
  unfold tdist
  rw [Fintype.sum_eq_single i]
  · simp only [Pi.sub_apply, unitVec, Pi.single_eq_same]
    exact_mod_cast cdist_sub_one_le (x i)
  · intro j hj
    simp [unitVec, Pi.single_eq_of_ne hj, cdist_self]

theorem cdist_coordEquiv_le_aux (q : ZMod N) (r s : Fin L) (hrs : s.val ≤ r.val) :
    cdist (coordEquiv L N (q, r)) (coordEquiv L N (q, s)) ≤ L := by
  unfold cdist
  have heq : coordEquiv L N (q, r) - coordEquiv L N (q, s) =
      ((r.val - s.val : ℕ) : ZMod (L * N)) := by
    rw [coordEquiv_apply, coordEquiv_apply]
    have : L * q.val + r.val = (L * q.val + s.val) + (r.val - s.val) := by omega
    rw [this, Nat.cast_add]; ring
  rw [heq]
  refine le_trans (natAbs_valMinAbs_le_val _) ?_
  rw [ZMod.val_natCast]
  refine le_trans (Nat.mod_le _ _) ?_
  have := r.isLt; omega

theorem cdist_coordEquiv_le (q : ZMod N) (r s : Fin L) :
    cdist (coordEquiv L N (q, r)) (coordEquiv L N (q, s)) ≤ L := by
  rcases le_total s.val r.val with h | h
  · exact cdist_coordEquiv_le_aux q r s h
  · rw [cdist_comm]; exact cdist_coordEquiv_le_aux q s r h

/-- Sites in the same block are within distance `d L`. -/
theorem tdist_le_of_blk_eq (x y : Site d L N) (h : blk y = blk x) :
    tdist x y ≤ (d : ℝ) * L := by
  have hx : x = siteEquiv L N d (blk x, ((siteEquiv L N d).symm x).2) := by
    simp [blk]
  have hy : y = siteEquiv L N d (blk x, ((siteEquiv L N d).symm y).2) := by
    rw [← h]; simp [blk]
  unfold tdist
  calc ∑ i, (cdist (x i) (y i) : ℝ) ≤ ∑ _i : Fin d, (L : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hxi : x i = coordEquiv L N (blk x i, ((siteEquiv L N d).symm x).2 i) := by
          have := congrFun hx i; exact this
        have hyi : y i = coordEquiv L N (blk x i, ((siteEquiv L N d).symm y).2 i) := by
          have := congrFun hy i; exact this
        rw [hxi, hyi]
        exact_mod_cast cdist_coordEquiv_le (L := L) (N := N) (blk x i) _ _
    _ = (d : ℝ) * L := by simp

/-! ### Hopping (row-sum) bound -/

omit [NeZero L] [NeZero N] in
theorem negLap_abs_offdiag (x y : Site d L N) (hxy : y ≠ x) :
    |negLap x y| = ∑ i : Fin d, ((if y = x + unitVec i then (1 : ℝ) else 0) +
      (if y = x - unitVec i then 1 else 0)) := by
  have hS : 0 ≤ ∑ i : Fin d, ((if y = x + unitVec i then (1 : ℝ) else 0) +
      (if y = x - unitVec i then 1 else 0)) :=
    Finset.sum_nonneg fun i _ => by positivity
  simp only [negLap, if_neg hxy, mul_zero, zero_sub, abs_neg]
  exact abs_of_nonneg hS

/-- The number of blocks sites `∑_y [B(y) = b] = L^d`. -/
theorem sum_fiber_const (q : Block d N) (c : ℝ) :
    ∑ y : Site d L N, (if blk y = q then c else 0) = (L : ℝ) ^ d * c := by
  rw [sum_fiber (fun _ => c), Finset.sum_const, Finset.card_univ, card_cell, nsmul_eq_mul]
  push_cast; ring

/-- **Combes–Thomas hopping bound for `A`, uniform in `N`:**
`∑_{y ≠ x} |A(x,y)| (e^{η d(x,y)} - 1) ≤ 2d (e^η - 1) + (a/L^d)(e^{η d L} - 1)`. -/
theorem balabanOp_hopping {a η : ℝ} (ha : 0 < a) (hη : 0 ≤ η) (x : Site d L N) :
    ∑ y ∈ Finset.univ.erase x, |balabanOp (d := d) (L := L) (N := N) a x y| *
        (Real.exp (η * tdist x y) - 1) ≤
      2 * d * (Real.exp η - 1) + a / (L : ℝ) ^ d * (Real.exp (η * (d * L)) - 1) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  set Q2 : Site d L N → ℝ := fun y => QtQ (d := d) (L := L) (N := N) x y with hQ2
  set S : Site d L N → ℝ := fun y => ∑ i : Fin d,
    ((if y = x + unitVec i then (1 : ℝ) else 0) + (if y = x - unitVec i then 1 else 0)) with hS
  set B : Site d L N → ℝ := fun y =>
    S y * (Real.exp η - 1) + a * Q2 y * (Real.exp (η * (d * L)) - 1) with hB
  have he1 : 0 ≤ Real.exp η - 1 := by linarith [Real.one_le_exp hη]
  have he2 : 0 ≤ Real.exp (η * (d * L)) - 1 := by
    linarith [Real.one_le_exp (mul_nonneg hη (by positivity : (0 : ℝ) ≤ d * L))]
  have hB_nn : ∀ y, 0 ≤ B y := fun y => by
    have : 0 ≤ S y := Finset.sum_nonneg fun i _ => by positivity
    have : 0 ≤ Q2 y := QtQ_nonneg x y
    simp only [hB]; positivity
  have hw_nn : ∀ y, 0 ≤ Real.exp (η * tdist x y) - 1 := fun y => by
    linarith [Real.one_le_exp (mul_nonneg hη (tdist_nonneg x y))]
  have hpt : ∀ y ∈ Finset.univ.erase x,
      |balabanOp (d := d) (L := L) (N := N) a x y| * (Real.exp (η * tdist x y) - 1) ≤ B y := by
    intro y hy
    have hyx : y ≠ x := Finset.ne_of_mem_erase hy
    have habs : |balabanOp (d := d) (L := L) (N := N) a x y| ≤ S y + a * Q2 y := by
      rw [balabanOp_apply]
      refine le_trans (abs_add_le _ _) ?_
      rw [negLap_abs_offdiag x y hyx, abs_of_nonneg (mul_nonneg ha.le (QtQ_nonneg x y))]
    have hSw : S y * (Real.exp (η * tdist x y) - 1) ≤ S y * (Real.exp η - 1) := by
      simp only [hS, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [add_mul, add_mul]
      refine add_le_add ?_ ?_
      · split_ifs with h
        · rw [one_mul, one_mul]
          have := tdist_add_unitVec_le x i
          rw [← h] at this
          have : η * tdist x y ≤ η := by nlinarith
          linarith [Real.exp_le_exp.mpr this]
        · simp
      · split_ifs with h
        · rw [one_mul, one_mul]
          have := tdist_sub_unitVec_le x i
          rw [← h] at this
          have : η * tdist x y ≤ η := by nlinarith
          linarith [Real.exp_le_exp.mpr this]
        · simp
    have hQw : a * Q2 y * (Real.exp (η * tdist x y) - 1) ≤
        a * Q2 y * (Real.exp (η * (d * L)) - 1) := by
      by_cases hb : blk y = blk x
      · have := tdist_le_of_blk_eq x y hb
        have : η * tdist x y ≤ η * (d * L) := mul_le_mul_of_nonneg_left this hη
        have := Real.exp_le_exp.mpr this
        have : 0 ≤ a * Q2 y := mul_nonneg ha.le (QtQ_nonneg x y)
        gcongr
      · have : Q2 y = 0 := by simp only [hQ2, QtQ_apply, if_neg hb]
        simp [this]
    calc |balabanOp (d := d) (L := L) (N := N) a x y| * (Real.exp (η * tdist x y) - 1)
        ≤ (S y + a * Q2 y) * (Real.exp (η * tdist x y) - 1) :=
          mul_le_mul_of_nonneg_right habs (hw_nn y)
      _ = S y * (Real.exp (η * tdist x y) - 1) + a * Q2 y * (Real.exp (η * tdist x y) - 1) := by
          ring
      _ ≤ B y := by simp only [hB]; linarith
  have hsumS : ∑ y, S y = 2 * d := by
    simp only [hS]
    rw [Finset.sum_comm]
    simp [Finset.sum_add_distrib]
    ring
  have hsumQ : ∑ y, Q2 y = 1 / (L : ℝ) ^ d := by
    simp only [hQ2, QtQ_apply]
    rw [sum_fiber_const]
    field_simp
  calc ∑ y ∈ Finset.univ.erase x, |balabanOp (d := d) (L := L) (N := N) a x y| *
          (Real.exp (η * tdist x y) - 1)
      ≤ ∑ y ∈ Finset.univ.erase x, B y := Finset.sum_le_sum hpt
    _ ≤ ∑ y, B y := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun y _ _ => hB_nn y)
    _ = (∑ y, S y) * (Real.exp η - 1) + a * (∑ y, Q2 y) * (Real.exp (η * (d * L)) - 1) := by
          simp only [hB, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    _ = 2 * d * (Real.exp η - 1) + a / (L : ℝ) ^ d * (Real.exp (η * (d * L)) - 1) := by
          rw [hsumS, hsumQ]; ring

/-- **(3) Exponential decay of `G = A⁻¹`, uniform in `N`** (any rate `η` obeying the
`N`-independent hopping condition), via the kernel-checked
`combes_thomas_propagator_decay`. -/
theorem balabanOp_decay {a η : ℝ} (ha : 0 < a) (hη : 0 ≤ η)
    (hcond : 2 * d * (Real.exp η - 1) + a / (L : ℝ) ^ d * (Real.exp (η * (d * L)) - 1) ≤
      coercConst d L a / 2) :
    IsUnit (balabanOp (d := d) (L := L) (N := N) a).det ∧
      ∀ x y : Site d L N, |(balabanOp (d := d) (L := L) (N := N) a)⁻¹ x y| ≤
        (2 / coercConst d L a) * Real.exp (-(η * tdist x y)) := by
  have hc := coercConst_pos (d := d) (L := L) ha
  have hm : 0 < Real.sqrt (coercConst d L a) := Real.sqrt_pos.mpr hc
  have hsq : Real.sqrt (coercConst d L a) ^ 2 = coercConst d L a := Real.sq_sqrt hc.le
  have := combes_thomas_propagator_decay (balabanOp (d := d) (L := L) (N := N) a) tdist
    hm hη (balabanOp_symm a)
    (fun u => by rw [hsq]; exact balabanOp_coercive ha u)
    tdist_self tdist_comm abs_tdist_sub_le
    (fun x => by rw [hsq]; exact le_trans (balabanOp_hopping ha hη x) hcond)
  rw [hsq] at this
  exact this

end Decay

section Headline

variable {d L : ℕ}

theorem exp_sub_one_le_two_mul {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    Real.exp t - 1 ≤ 2 * t := by
  rcases h0.lt_or_eq with ht | ht
  · have hb := Real.exp_bound_div_one_sub_of_interval' ht (by linarith)
    have h1t : 0 < 1 - t := by linarith
    have : 1 / (1 - t) ≤ 1 + 2 * t := by
      rw [div_le_iff₀ h1t]; nlinarith
    linarith
  · subst ht; simp

/-- The `N`-independent Combes–Thomas rate
`η(L,d,a) = min(1/2, c/(4K)) / (dL)`, `K = 2d + a/L^d`, `c = coercConst`. -/
noncomputable def decayRate (d L : ℕ) (a : ℝ) : ℝ :=
  min (1 / 2) (coercConst d L a / (4 * (2 * d + a / (L : ℝ) ^ d))) / (d * L)

theorem decayRate_pos [NeZero d] [NeZero L] {a : ℝ} (ha : 0 < a) : 0 < decayRate d L a := by
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hc := coercConst_pos (d := d) (L := L) ha
  unfold decayRate
  have : 0 < min (1 / 2 : ℝ) (coercConst d L a / (4 * (2 * d + a / (L : ℝ) ^ d))) :=
    lt_min (by norm_num) (by positivity)
  positivity

theorem decayRate_cond [NeZero d] [NeZero L] {a : ℝ} (ha : 0 < a) :
    2 * d * (Real.exp (decayRate d L a) - 1) +
        a / (L : ℝ) ^ d * (Real.exp (decayRate d L a * (d * L)) - 1) ≤
      coercConst d L a / 2 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hdL : (1 : ℝ) ≤ d * L := by nlinarith
  have hc := coercConst_pos (d := d) (L := L) ha
  set K : ℝ := 2 * d + a / (L : ℝ) ^ d with hK
  have hK0 : 0 < K := by positivity
  set t := min (1 / 2 : ℝ) (coercConst d L a / (4 * K)) with ht
  have ht0 : 0 ≤ t := le_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  have ht2 : t ≤ coercConst d L a / (4 * K) := min_le_right _ _
  have hη : decayRate d L a = t / (d * L) := rfl
  have hηt : decayRate d L a * (d * L) = t := by
    rw [hη]; field_simp
  have hηle : decayRate d L a ≤ t := by
    rw [hη, div_le_iff₀ (by positivity)]; nlinarith
  rw [hηt]
  have he : Real.exp (decayRate d L a) - 1 ≤ Real.exp t - 1 := by
    linarith [Real.exp_le_exp.mpr hηle]
  have het := exp_sub_one_le_two_mul ht0 ht1
  have hal : 0 ≤ a / (L : ℝ) ^ d := by positivity
  calc 2 * d * (Real.exp (decayRate d L a) - 1) + a / (L : ℝ) ^ d * (Real.exp t - 1)
      ≤ 2 * d * (Real.exp t - 1) + a / (L : ℝ) ^ d * (Real.exp t - 1) := by
        gcongr
    _ = K * (Real.exp t - 1) := by rw [hK]; ring
    _ ≤ K * (2 * t) := mul_le_mul_of_nonneg_left het hK0.le
    _ ≤ K * (2 * (coercConst d L a / (4 * K))) := by gcongr
    _ = coercConst d L a / 2 := by field_simp; ring

/-- **Stage 1 headline (Bałaban's linearised block propagator, uniform in the number of
blocks).** For block size `L ≥ 1`, dimension `d ≥ 1` and `a > 0` there are constants
`c = coercConst d L a > 0` and `η = decayRate d L a > 0`, depending only on `(d, L, a)`,
such that for **every** number of blocks `N ≥ 1`, on the periodic torus `(ℤ/LNℤ)^d`:
1. block Poincaré: `∑_x (φ(x) - (Qφ)(B(x)))² ≤ L² ⟨φ,-Δφ⟩`;
2. coercivity: `c ‖φ‖² ≤ ⟨φ, (-Δ + aQ*Q) φ⟩`;
3. `A = -Δ + a Q*Q` is invertible and `|A⁻¹(x,y)| ≤ (2/c) e^{-η |x-y|₁}` (torus ℓ¹ distance). -/
theorem balaban_stage1_block_propagator [NeZero d] [NeZero L] {a : ℝ} (ha : 0 < a) :
    0 < coercConst d L a ∧ 0 < decayRate d L a ∧
    ∀ (N : ℕ) [NeZero N],
      (∀ f : Site d L N → ℝ,
        ∑ x, (f x - (blockAvg (d := d) (L := L) (N := N)).mulVec f (blk x)) ^ 2 ≤
          (L : ℝ) ^ 2 * dirichlet f) ∧
      (∀ f : Site d L N → ℝ,
        coercConst d L a * ∑ x, f x ^ 2 ≤
          ∑ x, f x * (balabanOp (d := d) (L := L) (N := N) a).mulVec f x) ∧
      IsUnit (balabanOp (d := d) (L := L) (N := N) a).det ∧
      ∀ x y : Site d L N, |(balabanOp (d := d) (L := L) (N := N) a)⁻¹ x y| ≤
        (2 / coercConst d L a) * Real.exp (-(decayRate d L a * tdist x y)) := by
  refine ⟨coercConst_pos ha, decayRate_pos ha, fun N _ => ?_⟩
  have hdec := balabanOp_decay (d := d) (L := L) (N := N) ha (decayRate_pos ha).le
    (decayRate_cond ha)
  exact ⟨block_poincare, balabanOp_coercive ha, hdec.1, hdec.2⟩

end Headline

section DegreeCount

variable {d L N : ℕ} [NeZero L] [NeZero N]

theorem zmod_one_ne_zero {n : ℕ} (h : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro h1
  have := congrArg ZMod.val h1
  rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem zmod_two_ne_zero {n : ℕ} (h : 3 ≤ n) : (2 : ZMod n) ≠ 0 := by
  intro h2
  have h2' : ((2 : ℕ) : ZMod n) = 0 := by exact_mod_cast h2
  have := congrArg ZMod.val h2'
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- The `2d` nearest neighbours `x ± e_i` of a torus site. -/
noncomputable def nbrs (x : Site d L N) : Finset (Site d L N) :=
  Finset.univ.image fun p : Fin d × Bool => if p.2 then x + unitVec p.1 else x - unitVec p.1

omit [NeZero L] [NeZero N] in
/-- For `L N ≥ 3` the `2d` neighbours are distinct. -/
theorem card_nbrs (h : 3 ≤ L * N) (x : Site d L N) : (nbrs x).card = 2 * d := by
  unfold nbrs
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Nat.mul_comm]
  rintro ⟨i, b⟩ ⟨j, b'⟩ hij
  have hi := congrFun hij i
  have h1 := zmod_one_ne_zero (n := L * N) (by omega)
  have h2 := zmod_two_ne_zero (n := L * N) h
  by_cases hji : j = i
  · subst hji
    cases b <;> cases b' <;> simp [unitVec] at hi ⊢
    · exact h2 (by linear_combination -hi)
    · exact h2 (by linear_combination hi)
  · have hne : Pi.single (M := fun _ : Fin d => ZMod (L * N)) j (1 : ZMod (L * N)) i = 0 :=
      Pi.single_eq_of_ne (Ne.symm hji) _
    cases b <;> cases b' <;> simp [unitVec, hne] at hi <;> exact (h1 hi).elim

/-- The off-diagonal support of row `x` of `-Δ` is exactly the neighbour set (`L N ≥ 3`). -/
theorem negLap_offdiag_support (h : 3 ≤ L * N) (x : Site d L N) :
    (Finset.univ.erase x).filter (fun y => negLap x y ≠ 0) = nbrs x := by
  have h1 := zmod_one_ne_zero (n := L * N) (by omega)
  have hS : ∀ y : Site d L N, 0 ≤ ∑ i : Fin d,
      ((if y = x + unitVec i then (1 : ℝ) else 0) + (if y = x - unitVec i then 1 else 0)) :=
    fun y => Finset.sum_nonneg fun i _ => by positivity
  ext y
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, nbrs,
    Finset.mem_image, true_and]
  constructor
  · rintro ⟨hyx, hne⟩
    by_contra hno
    apply hne
    simp only [negLap, if_neg hyx, mul_zero, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hp : y ≠ x + unitVec i := fun hy => hno ⟨(i, true), by simp [hy]⟩
    have hm : y ≠ x - unitVec i := fun hy => hno ⟨(i, false), by simp [hy]⟩
    simp [hp, hm]
  · rintro ⟨⟨i, b⟩, rfl⟩
    have hei : unitVec (L := L) (N := N) i ≠ 0 := by
      intro h0
      have := congrFun h0 i
      simp [unitVec] at this
      exact h1 this
    refine ⟨?_, ?_⟩
    · cases b
      · simp only [Bool.false_eq_true, if_false]
        intro hx; apply hei
        have := congrArg (fun z => x - z) hx
        simpa using this
      · simp only [if_true]
        intro hx; apply hei
        have := congrArg (fun z => z - x) hx
        simpa using this
    · have hxne : (if b = true then x + unitVec i else x - unitVec i) ≠ x := by
        cases b
        · simp only [Bool.false_eq_true, if_false]
          intro hx; apply hei
          have := congrArg (fun z => x - z) hx
          simpa using this
        · simp only [if_true]
          intro hx; apply hei
          have := congrArg (fun z => z - x) hx
          simpa using this
      simp only [negLap, if_neg hxne, mul_zero, zero_sub, neg_ne_zero]
      apply ne_of_gt
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun j _ => by positivity)
        (Finset.mem_univ i))
      cases b <;> simp <;> (split_ifs <;> norm_num)

/-- **(5) Correct degree count:** for `L N ≥ 3`, every row of the `d`-dimensional torus
Laplacian has exactly `2d` non-zero off-diagonal entries. -/
theorem negLap_offdiag_card (h : 3 ≤ L * N) (x : Site d L N) :
    ((Finset.univ.erase x).filter (fun y => negLap x y ≠ 0)).card = 2 * d := by
  rw [negLap_offdiag_support h, card_nbrs h]

/-- In `d = 4` the count is `8`, so the degree hypothesis `≤ 6` of the existing corollary
`combes_thomas_4d_block_spin_decay` is **false** for the 4D torus Laplacian. -/
theorem negLap_4d_degree_eight (h : 3 ≤ L * N) (x : Site 4 L N) :
    ((Finset.univ.erase x).filter (fun y => negLap x y ≠ 0)).card = 8 :=
  negLap_offdiag_card h x

theorem negLap_4d_not_degree_six (h : 3 ≤ L * N) :
    ¬ ∀ x : Site 4 L N, ((Finset.univ.erase x).filter (fun y => negLap x y ≠ 0)).card ≤ 6 := by
  intro hall
  have := hall 0
  rw [negLap_4d_degree_eight h] at this
  omega

/-- The bare Laplacian has the constant zero mode: `⟨1, −Δ 1⟩ = 0`. -/
theorem dirichlet_const (c : ℝ) : dirichlet (fun _ : Site d L N => c) = 0 := by
  simp [dirichlet]

/-- Hence `−Δ` alone is not coercive on the torus: the mass in Stage 1 comes from `a Q*Q`. -/
theorem negLap_not_coercive :
    ¬ ∃ m : ℝ, 0 < m ∧ ∀ f : Site d L N → ℝ, m * ∑ x, f x ^ 2 ≤ ∑ x, f x * negLap.mulVec f x := by
  rintro ⟨m, hm, h⟩
  have h1 := h (fun _ => 1)
  rw [negLap_quadForm, dirichlet_const] at h1
  have hcard : (0 : ℝ) < ∑ _x : Site d L N, (1 : ℝ) ^ 2 := by
    simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast Fintype.card_pos
  nlinarith

end DegreeCount

section Gauge

open MathIR.YM.BalabanCombesThomasPropagatorAndSchurDet

variable {d L N : ℕ} [NeZero L] [NeZero N]

/-- Oriented links `(x, μ)` (from `x` to `x + e_μ`), indexed like `TorusEdge = TorusVert × Fin 4`
in `SU2PeriodicTorus4DConstructionBridge`. -/
abbrev Link (d L N : ℕ) := Site d L N × Fin d

/-- Linearised plaquette (field strength) of a real 1-form at the trivial background:
`F_{μν}(x) = A_ν(x+e_μ) - A_ν(x) - A_μ(x+e_ν) + A_μ(x)`, i.e. `(dA)_{μν}`. -/
def fieldStrength (A : Link d L N → ℝ) (x : Site d L N) (μ ν : Fin d) : ℝ :=
  (A (x + unitVec μ, ν) - A (x, ν)) - (A (x + unitVec ν, μ) - A (x, μ))

/-- Lattice divergence `(δA)(x) = ∑_μ (A_μ(x) - A_μ(x - e_μ))` (backward differences). -/
def divergence (A : Link d L N → ℝ) (x : Site d L N) : ℝ :=
  ∑ μ : Fin d, (A (x, μ) - A (x - unitVec μ, μ))

/-- Feynman-gauge quadratic form at the trivial background:
`½ ∑_x ∑_{μ,ν} F_{μν}(x)² + ∑_x (δA)(x)²` (`= ‖dA‖² + ‖δA‖²`; the `½` turns the ordered-pair
sum into the plaquette sum since `F_{μμ} = 0`, `F_{νμ} = -F_{μν}`). -/
noncomputable def feynmanForm (A : Link d L N → ℝ) : ℝ :=
  ∑ x, ∑ μ : Fin d, ∑ ν : Fin d, fieldStrength A x μ ν ^ 2 / 2 + ∑ x, divergence A x ^ 2

/-- Summation by parts twice: `∑ (∂_e f)(∂_{e'} g) = ∑ (∂*_{e'} f)(∂*_e g)`. -/
theorem sum_fwd_mul_fwd (f g : Site d L N → ℝ) (e e' : Site d L N) :
    ∑ x, (f (x + e) - f x) * (g (x + e') - g x) =
      ∑ x, (f x - f (x - e')) * (g x - g (x - e)) := by
  have s1 : ∑ x, f (x + e) * g x = ∑ x, f x * g (x - e) := by
    rw [← Equiv.sum_comp (Equiv.addRight e) (fun x => f x * g (x - e))]
    simp
  have s2 : ∑ x, f x * g (x + e') = ∑ x, f (x - e') * g x := by
    rw [← Equiv.sum_comp (Equiv.addRight e') (fun x => f (x - e') * g x)]
    simp
  have s3 : ∑ x, f (x + e) * g (x + e') = ∑ x, f (x - e') * g (x - e) := by
    rw [← Equiv.sum_comp (Equiv.addRight (e + e')) (fun x => f (x - e') * g (x - e))]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addRight]
    congr 2 <;> abel
  have eL : ∑ x, (f (x + e) - f x) * (g (x + e') - g x) =
      ∑ x, f (x + e) * g (x + e') - ∑ x, f (x + e) * g x - ∑ x, f x * g (x + e') +
        ∑ x, f x * g x := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have eR : ∑ x, (f x - f (x - e')) * (g x - g (x - e)) =
      ∑ x, f x * g x - ∑ x, f x * g (x - e) - ∑ x, f (x - e') * g x +
        ∑ x, f (x - e') * g (x - e) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [eL, eR, s1, s2, s3]; ring

/-- **(4a) Feynman-gauge identification at the trivial background (any `d`, in particular
`d = 4`):** `‖dA‖² + ‖δA‖² = ∑_μ ⟨A_μ, -Δ A_μ⟩`, i.e. `δd + dδ` acts as the scalar
Laplacian on each component. -/
theorem feynmanForm_eq_sum_dirichlet (A : Link d L N → ℝ) :
    feynmanForm A = ∑ μ : Fin d, dirichlet (fun x => A (x, μ)) := by
  unfold feynmanForm dirichlet divergence
  -- divergence squared as a double sum
  have hdiv : ∀ x, (∑ μ : Fin d, (A (x, μ) - A (x - unitVec μ, μ))) ^ 2 =
      ∑ μ : Fin d, ∑ ν : Fin d,
        (A (x, ν) - A (x - unitVec ν, ν)) * (A (x, μ) - A (x - unitVec μ, μ)) := by
    intro x
    rw [sq, Finset.sum_mul_sum, Finset.sum_comm]
  simp_rw [hdiv]
  -- per (μ, ν) identity
  have hpair : ∀ μ ν : Fin d,
      ∑ x, fieldStrength A x μ ν ^ 2 / 2 +
        ∑ x, (A (x, ν) - A (x - unitVec ν, ν)) * (A (x, μ) - A (x - unitVec μ, μ)) =
      ∑ x, ((A (x + unitVec ν, μ) - A (x, μ)) ^ 2 + (A (x + unitVec μ, ν) - A (x, ν)) ^ 2) / 2 := by
    intro μ ν
    have hsbp := sum_fwd_mul_fwd (fun z => A (z, ν)) (fun z => A (z, μ)) (unitVec μ) (unitVec ν)
    rw [← hsbp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold fieldStrength; ring
  -- reorganise the left-hand side
  have hL : ∑ x, ∑ μ : Fin d, ∑ ν : Fin d, fieldStrength A x μ ν ^ 2 / 2 +
      ∑ x, ∑ μ : Fin d, ∑ ν : Fin d,
        (A (x, ν) - A (x - unitVec ν, ν)) * (A (x, μ) - A (x - unitVec μ, μ)) =
      ∑ μ : Fin d, ∑ ν : Fin d, (∑ x, fieldStrength A x μ ν ^ 2 / 2 +
        ∑ x, (A (x, ν) - A (x - unitVec ν, ν)) * (A (x, μ) - A (x - unitVec μ, μ))) := by
    simp only [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_comm]
  rw [hL]
  simp_rw [hpair]
  -- symmetrise
  have hsym : ∑ μ : Fin d, ∑ ν : Fin d, ∑ x : Site d L N,
      (A (x + unitVec μ, ν) - A (x, ν)) ^ 2 =
      ∑ μ : Fin d, ∑ ν : Fin d, ∑ x : Site d L N, (A (x + unitVec ν, μ) - A (x, μ)) ^ 2 :=
    Finset.sum_comm
  have hsplit : ∑ μ : Fin d, ∑ ν : Fin d, ∑ x : Site d L N,
      ((A (x + unitVec ν, μ) - A (x, μ)) ^ 2 + (A (x + unitVec μ, ν) - A (x, ν)) ^ 2) / 2 =
      (∑ μ : Fin d, ∑ ν : Fin d, ∑ x : Site d L N, (A (x + unitVec ν, μ) - A (x, μ)) ^ 2 +
        ∑ μ : Fin d, ∑ ν : Fin d, ∑ x : Site d L N, (A (x + unitVec μ, ν) - A (x, ν)) ^ 2) / 2 := by
    simp only [add_div, Finset.sum_add_distrib, Finset.sum_div]
  rw [hsplit, hsym]
  refine (Eq.trans (by ring) ?_)
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_comm]

/-- The linearised gauge operator on 1-forms at the trivial background in Feynman gauge, with
the componentwise block-averaging term: `(𝒜 A)_μ = (-Δ + a Q*Q) A_μ`. -/
noncomputable def gaugeOp (a : ℝ) : Matrix (Link d L N) (Link d L N) ℝ := fun p q =>
  if p.2 = q.2 then balabanOp (d := d) (L := L) (N := N) a p.1 q.1 else 0

theorem gaugeOp_mulVec (a : ℝ) (A : Link d L N → ℝ) (x : Site d L N) (μ : Fin d) :
    (gaugeOp (d := d) (L := L) (N := N) a).mulVec A (x, μ) =
      (balabanOp (d := d) (L := L) (N := N) a).mulVec (fun y => A (y, μ)) x := by
  simp only [Matrix.mulVec, dotProduct, gaugeOp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_eq_single μ]
  · simp
  · intro ν hν; simp [Ne.symm hν]

/-- **(4b) Identification of the 1-form quadratic form:**
`⟨A, 𝒜 A⟩ = ‖dA‖² + ‖δA‖² + a ∑_μ ‖Q A_μ‖²` (Feynman gauge, trivial background). -/
theorem gaugeOp_quadForm (a : ℝ) (A : Link d L N → ℝ) :
    ∑ p, A p * (gaugeOp (d := d) (L := L) (N := N) a).mulVec A p =
      feynmanForm A + a * ∑ μ : Fin d,
        ∑ y, ((blockAvg (d := d) (L := L) (N := N)).mulVec (fun x => A (x, μ)) y) ^ 2 := by
  rw [feynmanForm_eq_sum_dirichlet, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp_rw [gaugeOp_mulVec]
  exact balabanOp_quadForm a (fun x => A (x, μ))

theorem gaugeOp_coercive {a : ℝ} (ha : 0 < a) (A : Link d L N → ℝ) :
    coercConst d L a * ∑ p, A p ^ 2 ≤
      ∑ p, A p * (gaugeOp (d := d) (L := L) (N := N) a).mulVec A p := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun x μ => A (x, μ) * _)]
  refine Finset.sum_le_sum fun μ _ => ?_
  simp_rw [gaugeOp_mulVec]
  exact balabanOp_coercive ha (fun x => A (x, μ))

/-- Pseudo-distance on links: torus distance of the base points. -/
noncomputable def ldist (p q : Link d L N) : ℝ := tdist p.1 q.1

/-- **(4c) Decay of the linearised Feynman-gauge propagator, uniform in `N`.** -/
theorem gaugeOp_decay [NeZero d] {a : ℝ} (ha : 0 < a) :
    IsUnit (gaugeOp (d := d) (L := L) (N := N) a).det ∧
      ∀ p q : Link d L N, |(gaugeOp (d := d) (L := L) (N := N) a)⁻¹ p q| ≤
        (2 / coercConst d L a) * Real.exp (-(decayRate d L a * ldist p q)) := by
  have hc := coercConst_pos (d := d) (L := L) ha
  have hη := (decayRate_pos (d := d) (L := L) ha).le
  have hm : 0 < Real.sqrt (coercConst d L a) := Real.sqrt_pos.mpr hc
  have hsq : Real.sqrt (coercConst d L a) ^ 2 = coercConst d L a := Real.sq_sqrt hc.le
  have hsymm : ∀ p q : Link d L N, gaugeOp (d := d) (L := L) (N := N) a p q = gaugeOp a q p := by
    intro p q
    simp only [gaugeOp, balabanOp_symm a p.1 q.1, eq_comm (a := p.2)]
  have hhop : ∀ p : Link d L N,
      ∑ q ∈ Finset.univ.erase p, |gaugeOp (d := d) (L := L) (N := N) a p q| *
        (Real.exp (decayRate d L a * ldist p q) - 1) ≤ coercConst d L a / 2 := by
    rintro ⟨x, μ⟩
    rw [Finset.sum_erase _ (by simp [ldist, tdist_self])]
    rw [Fintype.sum_prod_type]
    have : ∀ y : Site d L N, ∑ ν : Fin d,
        |gaugeOp (d := d) (L := L) (N := N) a (x, μ) (y, ν)| *
          (Real.exp (decayRate d L a * ldist (x, μ) (y, ν)) - 1) =
        |balabanOp (d := d) (L := L) (N := N) a x y| *
          (Real.exp (decayRate d L a * tdist x y) - 1) := by
      intro y
      rw [Fintype.sum_eq_single μ]
      · simp [gaugeOp, ldist]
      · intro ν hν; simp [gaugeOp, Ne.symm hν]
    simp_rw [this]
    rw [← Finset.sum_erase (Finset.univ)
      (f := fun y => |balabanOp (d := d) (L := L) (N := N) a x y| *
        (Real.exp (decayRate d L a * tdist x y) - 1)) (a := x) (by simp [tdist_self])]
    exact le_trans (balabanOp_hopping ha hη x) (decayRate_cond ha)
  have := combes_thomas_propagator_decay (gaugeOp (d := d) (L := L) (N := N) a) ldist
    hm hη hsymm
    (fun u => by rw [hsq]; exact gaugeOp_coercive ha u)
    (fun p => tdist_self p.1) (fun p q => tdist_comm p.1 q.1)
    (fun p q r => abs_tdist_sub_le p.1 q.1 r.1)
    (fun p => by rw [hsq]; exact hhop p)
  rw [hsq] at this
  exact this

/-- **(4) `d = 4` gauge corollary.** On `(ℤ/LNℤ)⁴` at the trivial background in Feynman gauge,
for every `N ≥ 1`: the quadratic form of `𝒜` is `‖dA‖² + ‖δA‖² + a∑_μ‖QA_μ‖²`, it is
`c`-coercive, and `|𝒜⁻¹((x,μ),(y,ν))| ≤ (2/c) e^{-η|x-y|₁}`, with `c, η` independent of `N`. -/
theorem balaban_stage1_gauge_4d {a : ℝ} (ha : 0 < a) (N : ℕ) [NeZero N] :
    (∀ A : Link 4 L N → ℝ,
      ∑ p, A p * (gaugeOp (d := 4) (L := L) (N := N) a).mulVec A p =
        feynmanForm A + a * ∑ μ : Fin 4,
          ∑ y, ((blockAvg (d := 4) (L := L) (N := N)).mulVec (fun x => A (x, μ)) y) ^ 2) ∧
    (∀ A : Link 4 L N → ℝ, feynmanForm A = ∑ μ : Fin 4, dirichlet (fun x => A (x, μ))) ∧
    (∀ A : Link 4 L N → ℝ, coercConst 4 L a * ∑ p, A p ^ 2 ≤
      ∑ p, A p * (gaugeOp (d := 4) (L := L) (N := N) a).mulVec A p) ∧
    IsUnit (gaugeOp (d := 4) (L := L) (N := N) a).det ∧
    ∀ p q : Link 4 L N, |(gaugeOp (d := 4) (L := L) (N := N) a)⁻¹ p q| ≤
      (2 / coercConst 4 L a) * Real.exp (-(decayRate 4 L a * ldist p q)) := by
  have hdec := gaugeOp_decay (d := 4) (L := L) (N := N) ha
  exact ⟨gaugeOp_quadForm a, feynmanForm_eq_sum_dirichlet, gaugeOp_coercive ha, hdec.1, hdec.2⟩

end Gauge

end MathIR.YM.BalabanStage1BlockPropagator

#print axioms MathIR.YM.BalabanStage1BlockPropagator.cube_poincare
#print axioms MathIR.YM.BalabanStage1BlockPropagator.block_poincare
#print axioms MathIR.YM.BalabanStage1BlockPropagator.balabanOp_coercive
#print axioms MathIR.YM.BalabanStage1BlockPropagator.balabanOp_hopping
#print axioms MathIR.YM.BalabanStage1BlockPropagator.balabanOp_decay
#print axioms MathIR.YM.BalabanStage1BlockPropagator.balaban_stage1_block_propagator
#print axioms MathIR.YM.BalabanStage1BlockPropagator.feynmanForm_eq_sum_dirichlet
#print axioms MathIR.YM.BalabanStage1BlockPropagator.gaugeOp_quadForm
#print axioms MathIR.YM.BalabanStage1BlockPropagator.balaban_stage1_gauge_4d
#print axioms MathIR.YM.BalabanStage1BlockPropagator.negLap_4d_not_degree_six
#print axioms MathIR.YM.BalabanStage1BlockPropagator.negLap_not_coercive
#print axioms MathIR.YM.BalabanStage1BlockPropagator.block_poincare_of_blockAvg_zero
#print axioms MathIR.YM.BalabanStage1BlockPropagator.gaugeOp_coercive
#print axioms MathIR.YM.BalabanStage1BlockPropagator.gaugeOp_decay
#print axioms MathIR.YM.BalabanStage1BlockPropagator.negLap_offdiag_card
#print axioms MathIR.YM.BalabanStage1BlockPropagator.negLap_4d_degree_eight
