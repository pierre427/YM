/-
  MathIR/YM/BalabanStage6AxialBridge.lean
  ---------------------------------------
  Bałaban programme, Stage 6 (bridge round 2, 2026-12-02).  Toolchain: the `math_ir` package's
  `leanprover/lean4:v4.32.0`, Mathlib.
  Imports (not edited): `BalabanStage5CoarseConditional` (hence Stages 3–4) and
  `BalabanSmallFieldHaarBallVolume` (Haar volume of small balls on the SAME quaternion `SU2`).
  Report: `ym_bridge_round2/BALABAN_STAGE6_REPORT.md`.

  Kernel-checked (axioms `propext, Classical.choice, Quot.sound` only):
  1. STEP 1, the axial precision.  Linear regularity (`lreg_global`, linearisation of Stage 4's
     `reg_internal`/`reg_cross`): a real 1-form vanishing on the tree and axis links obeys
     `|f_ℓ| ≤ regConst(d,s) · max_p |(df)_p|`.  Hence `axialK_posDef` (UNCONDITIONAL, all
     `d, s, N`; discharges the guard `K_posDef`) and `axialK_coercive`:
     `c ‖y‖² ≤ ⟨y, K y⟩`, `c = axCoerc = s² / (|Free| · regConst²)`; `(K⁻¹)_{ii} ≤ 1/c`;
     `refTail_le`: the axial reference puts mass `≤ 2|Free| e^{−c p²/2}` outside the box
     (`large_field_ν`).  OBSTRUCTION `CoarseConditionedBridge.refTail_le_εL` + `refTail_pos`:
     every bridge has `εL ≥ refTail p > 0`, independent of `β`: `εL(β) → 0` at FIXED `p` is
     impossible; `p = p(β) → ∞` is required.
  2. STEP 4, large field for the EXACT conditional law at the trivial background `oneCfg`
     (coarse field `1`).  `hemi_le`: `κ_β(lowerHemi) ≤ e^{−β/regConst²} / Zlow β`;
     `largeField_exact_le` (`s²p² ≤ β`): `stage5FluctLaw(box ᶜ) ≤ e^{−s²p²/(4 regConst²)} / Zlow β`,
     `Zlow β = e^{−8|Λ|d²} (⌈4√β⌉+1)^{−4|NT|}` (`Zlow_le_condZ`, from the Haar ball volume).
     Mechanism: Stage 4 regularity at trivial coarse field (`qd_link_le_wilsonDev`) turns a large
     or chart-failing link into action.
  3. STEP 3, Wilson part of `quad_approx`.  `plaq_chart_a0` (exact gnomonic plaquette identity),
     `plaq_taylor` (`|1 − ½tr U_p − ½|a+b−c−e|²| ≤ 42 η³`, `η ≤ 1/12`), `wilson_quad_approx_free`
     (`|β wilsonDev − ½⟨y,Ky⟩| ≤ 42|Λ|d² s³p³/√β` on the box, `144 s²p² ≤ β`) and the Haar-Jacobian
     bound `logHaarJac_bound`; the CANDIDATE δ `delta6` and `tendsto_delta6`
     (`δ₆(β, β^{1/8}) → 0`).  [conjecture] target δ (excludes the fold term `δ_fold`); NO theorem
     gives `ExactAxialDensity` at this δ.
  4. STEP 5, assembly.  `coarseConditionedBridge_of_density`: an `ExactAxialDensity β p δ` (exact
     law = axial Gaussian with density `w = r e^{−V}`, `|V| ≤ δ` on the box) yields a
     `CoarseConditionedBridge oneCfg β p δ (eps6 β p)`; every other field is a theorem.
     `tendsto_eps6`: `eps6 β β^{1/8} → 0`; headline `stage6_bridge_eventually` (it accepts ANY δ;
     no theorem links `delta6` to the δ of `ExactAxialDensity`).
  STEP 2 (`GnomonicHaarDensity`) is a precise `Prop`, NOT proved and NOT an axiom.

  classification: derived_lemma (Steps 1, 3, 4, limits) + interface_definition
  (`ExactAxialDensity`, `GnomonicHaarDensity`).  Classical.
  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - NO instance of `CoarseConditionedBridge` is constructed: the `density` field (the exact law as
    a density w.r.t. the axial Gaussian, with `|log(w/r)| ≤ δ` on the box) is the remaining input
    (`ExactAxialDensity`).  It needs `GnomonicHaarDensity` (unproved), a Lebesgue density for
    `multivariateGaussian`, the product change of variables over all free links, and the
    chart-fold (lower-hemisphere lift) term.  `plaq_taylor`/`wilson_quad_approx_free` and
    `logHaarJac_bound` bound the Wilson and Haar parts of `log w` only.
  - Trivial background only (`oneCfg`, coarse field `1`); no covariant `K_U`, no non-critical
    background, no linear term.
  - Constants are N-dependent and astronomically weak (`axCoerc ∝ 1/|Free|` from a sup-norm
    Poincaré inequality; `Zlow` is a crude volume bound): for `d = 4, s = 2, N = 1`, all of
    `eps6, δ₆ ≤ 0.1` first at `β ≈ 10^32` (report §6).  No Combes–Thomas decay of `K⁻¹`.
  - `εL → 0` only along `p(β) → ∞`; at fixed `p` it is impossible (`refTail_le_εL`).
  - Single scale; no induction, no mass gap.
  - Does NOT verify `src/mlx2/` inference runtime code (`scope: "mlx2_runtime"` is separate).
-/
import MathIR.YM.BalabanStage5CoarseConditional
import MathIR.YM.BalabanSmallFieldHaarBallVolume

set_option maxHeartbeats 1000000
set_option autoImplicit false

open scoped BigOperators ENNReal Matrix
open Finset
open MeasureTheory ProbabilityTheory

namespace MathIR.YM.BalabanStage6

open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage3BackgroundField
open MathIR.YM.BalabanStage4Regularity
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar

variable {d s N : ℕ} [NeZero s] [NeZero N]

/-- Linear plaquette (curl) of a real 1-form in the plane `(κ, μ)`, any order. -/
def lcurl (f : Link d s N → ℝ) (x : Site d s N) (κ μ : Fin d) : ℝ :=
  f (x, κ) + f (x + unitVec κ, μ) - f (x + unitVec μ, κ) - f (x, μ)

/-- **Linear regularity inside one block** (linearisation of Stage 4's `reg_internal`). -/
theorem lreg_internal (f : Link d s N → ℝ) (hT : ∀ ℓ, IsTree ℓ → f ℓ = 0) {M : ℝ}
    (hP : ∀ x κ μ, |lcurl f x κ μ| ≤ M) (q : Block d N)
    (μ : Fin d) : ∀ (n : ℕ) (r : Cell d s), (r μ).val + 1 < s →
      ∑ j ∈ Finset.univ.filter (· < μ), (r j).val = n →
      |f (siteEquiv s N d (q, r), μ)| ≤ n * M := by
  intro n
  induction n with
  | zero =>
    intro r hμ hsum
    have hz : ∀ j < μ, (r j).val = 0 := fun j hj =>
      (Finset.sum_eq_zero_iff.mp hsum) j (by simp [hj])
    rw [hT _ ((isTree_siteEquiv q r μ).mpr ⟨hz, hμ⟩)]; simp
  | succ n ih =>
    intro r hμ hsum
    set T := Finset.univ.filter fun j : Fin d => j < μ ∧ (r j).val ≠ 0 with hT'
    have hTne : T.Nonempty := by
      by_contra hcon
      rw [Finset.not_nonempty_iff_eq_empty] at hcon
      have : ∑ j ∈ Finset.univ.filter (· < μ), (r j).val = 0 :=
        Finset.sum_eq_zero fun j hj => by
          by_contra hne
          have : j ∈ T := by simp only [hT', Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2, hne⟩
          rw [hcon] at this; simp at this
      omega
    set κ := T.min' hTne with hκ
    have hκT : κ ∈ T := Finset.min'_mem T hTne
    simp only [hT', Finset.mem_filter] at hκT
    obtain ⟨-, hκμ, hκ0⟩ := hκT
    have hmin : ∀ j < κ, (r j).val = 0 := by
      intro j hj
      by_contra hne
      have : κ ≤ j := Finset.min'_le T j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hj hκμ, hne⟩)
      exact absurd hj (not_lt.mpr this)
    set r' := cellPred r κ with hr'
    have hκne : κ ≠ μ := ne_of_lt hκμ
    have hr'μ : r' μ = r μ := cellPred_val_ne (Ne.symm hκne)
    have hr'κ : (r' κ).val + 1 = (r κ).val := by rw [hr', cellPred_val_self]; omega
    have hr'κs : (r' κ).val + 1 < s := by rw [hr'κ]; exact (r κ).isLt
    have hr'μs : (r' μ).val + 1 < s := by rw [hr'μ]; exact hμ
    have hsum' : ∑ j ∈ Finset.univ.filter (· < μ), (r' j).val = n := by
      have := sum_cellPred r κ (Finset.univ.filter (· < μ)) (by simp [hκμ]) hκ0
      rw [show cellPred r κ = r' from rfl] at this
      omega
    have hIH := ih r' hr'μs hsum'
    set x' := siteEquiv s N d (q, r') with hx'
    have hxκ : x' + unitVec κ = siteEquiv s N d (q, r) := by
      rw [hx', ← siteEquiv_update q r' κ (r κ) (by omega), hr', update_cellPred]
    set rμ := Function.update r' μ ⟨(r' μ).val + 1, hr'μs⟩ with hrμ
    have hxμ : x' + unitVec μ = siteEquiv s N d (q, rμ) := by
      rw [hx', ← siteEquiv_update q r' μ ⟨(r' μ).val + 1, hr'μs⟩ rfl]
    have hA : f (x', κ) = 0 := by
      refine hT _ ((isTree_siteEquiv q r' κ).mpr ⟨fun j hj => ?_, hr'κs⟩)
      rw [hr', cellPred_val_ne (ne_of_lt hj)]; exact hmin j hj
    have hC : f (x' + unitVec μ, κ) = 0 := by
      rw [hxμ]
      refine hT _ ((isTree_siteEquiv q rμ κ).mpr ⟨fun j hj => ?_, ?_⟩)
      · rw [hrμ, Function.update_of_ne (ne_of_lt (lt_trans hj hκμ)), hr',
          cellPred_val_ne (ne_of_lt hj)]
        exact hmin j hj
      · rw [hrμ, Function.update_of_ne hκne]; exact hr'κs
    have hp := hP x' κ μ
    unfold lcurl at hp
    rw [hA, hC, hxκ] at hp
    have h1 := abs_sub_abs_le_abs_sub (f (siteEquiv s N d (q, r), μ)) (f (x', μ))
    have h2 : f (siteEquiv s N d (q, r), μ) - f (x', μ) =
        0 + f (siteEquiv s N d (q, r), μ) - 0 - f (x', μ) := by ring
    rw [h2] at h1
    push_cast
    linarith

theorem lreg_internal_le (f : Link d s N → ℝ) (hT : ∀ ℓ, IsTree ℓ → f ℓ = 0) {M : ℝ}
    (hM : 0 ≤ M) (hP : ∀ x κ μ, |lcurl f x κ μ| ≤ M) (q : Block d N)
    (r : Cell d s) (μ : Fin d) (hμ : (r μ).val + 1 < s) :
    |f (siteEquiv s N d (q, r), μ)| ≤ regLen d s * M := by
  refine (lreg_internal f hT hP q μ _ r hμ rfl).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hM
  exact_mod_cast (sum_filter_lt_le r μ).trans (sum_lt_le_regLen r μ)


/-- **Linear regularity for crossing links** (linearisation of Stage 4's `reg_cross`; the axis
link carries the coarse field, here `0`). -/
theorem lreg_cross (f : Link d s N → ℝ) (hT : ∀ ℓ, IsTree ℓ → f ℓ = 0)
    (hA : ∀ qμ, f (axLink qμ) = 0) {M : ℝ} (hM : 0 ≤ M)
    (hP : ∀ x κ μ, |lcurl f x κ μ| ≤ M)
    (q : Block d N) (μ : Fin d) : ∀ (n : ℕ) (r : Cell d s), (r μ).val + 1 = s →
      ∑ j ∈ Finset.univ.filter (· ≠ μ), (r j).val = n →
      |f (siteEquiv s N d (q, r), μ)| ≤ n * ((1 + 2 * regLen d s) * M) := by
  have hint : ∀ (q' : Block d N) (r : Cell d s) (κ : Fin d), (r κ).val + 1 < s →
      |f (siteEquiv s N d (q', r), κ)| ≤ regLen d s * M :=
    fun q' r κ h => lreg_internal_le f hT hM hP q' r κ h
  intro n
  induction n with
  | zero =>
    intro r hμ hsum
    have hr : r = lineCell μ ⟨s - 1, last_lt⟩ := by
      funext j
      by_cases hj : j = μ
      · subst hj; ext; simp [lineCell]; omega
      · have := (Finset.sum_eq_zero_iff.mp hsum) j (by simp [hj])
        ext; simp [lineCell, Function.update_of_ne hj, this]
    have := hA (q, μ)
    simp only [axLink] at this
    rw [hr, this]; simp
  | succ n ih =>
    intro r hμ hsum
    obtain ⟨κ, hκF, hκ0⟩ : ∃ κ ∈ Finset.univ.filter (· ≠ μ), (r κ).val ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rw [Finset.sum_eq_zero hcon] at hsum; omega
    have hκne : κ ≠ μ := by simpa using hκF
    set r' := cellPred r κ with hr'
    have hr'μ : r' μ = r μ := cellPred_val_ne (Ne.symm hκne)
    have hr'κ : (r' κ).val + 1 = (r κ).val := by rw [hr', cellPred_val_self]; omega
    have hr'κs : (r' κ).val + 1 < s := by rw [hr'κ]; exact (r κ).isLt
    have hsum' : ∑ j ∈ Finset.univ.filter (· ≠ μ), (r' j).val = n := by
      have := sum_cellPred r κ _ hκF hκ0
      rw [show cellPred r κ = r' from rfl] at this
      omega
    have hIH := ih r' (by rw [hr'μ]; exact hμ) hsum'
    set x' := siteEquiv s N d (q, r') with hx'
    have hxκ : x' + unitVec κ = siteEquiv s N d (q, r) := by
      rw [hx', ← siteEquiv_update q r' κ (r κ) (by omega), hr', update_cellPred]
    have hxμ : x' + unitVec μ =
        siteEquiv s N d (q + Pi.single μ 1, Function.update r' μ 0) :=
      siteEquiv_cross q r' μ (by rw [hr'μ]; exact hμ)
    have hAk := hint q r' κ hr'κs
    have hC : |f (x' + unitVec μ, κ)| ≤ regLen d s * M := by
      rw [hxμ]; refine hint _ _ κ ?_
      rw [Function.update_of_ne hκne]; exact hr'κs
    have hp := hP x' κ μ
    unfold lcurl at hp
    rw [hxκ] at hp
    have key : f (siteEquiv s N d (q, r), μ) =
        (f (x', κ) + f (siteEquiv s N d (q, r), μ) - f (x' + unitVec μ, κ) - f (x', μ))
          - f (x', κ) + f (x' + unitVec μ, κ) + f (x', μ) := by ring
    have h3 : |f (siteEquiv s N d (q, r), μ)| ≤ M + |f (x', κ)| + |f (x' + unitVec μ, κ)| +
        |f (x', μ)| := by
      rw [key]
      refine (abs_add_le _ _).trans ?_
      refine add_le_add ?_ le_rfl
      refine (abs_add_le _ _).trans ?_
      refine add_le_add ?_ le_rfl
      refine (abs_sub _ _).trans ?_
      linarith
    push_cast
    have hL : (0 : ℝ) ≤ regLen d s := by positivity
    nlinarith

/-- **Linear regularity, global form**: a real 1-form vanishing on the in-block tree links and on
the axis links obeys `|f_ℓ| ≤ regConst d s · M` if every linear plaquette is `≤ M`. -/
theorem lreg_global (f : Link d s N → ℝ) (hT : ∀ ℓ, IsTree ℓ → f ℓ = 0)
    (hA : ∀ qμ, f (axLink qμ) = 0) {M : ℝ} (hM : 0 ≤ M)
    (hP : ∀ x κ μ, |lcurl f x κ μ| ≤ M) (ℓ : Link d s N) :
    |f ℓ| ≤ regConst d s * M := by
  obtain ⟨x, μ⟩ := ℓ
  obtain ⟨⟨q, r⟩, rfl⟩ := (siteEquiv s N d).surjective x
  have hr := (r μ).isLt
  have hL : (0 : ℝ) ≤ regLen d s := by positivity
  rcases Nat.lt_or_ge ((r μ).val + 1) s with h | h
  · refine (lreg_internal_le f hT hM hP q r μ h).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hM
    unfold regConst; push_cast; nlinarith
  · have hc := lreg_cross f hT hA hM hP q μ _ r (by omega) rfl
    refine hc.trans ?_
    have h1 : ((∑ j ∈ Finset.univ.filter (· ≠ μ), (r j).val : ℕ) : ℝ) ≤ regLen d s := by
      exact_mod_cast sum_lt_le_regLen r μ
    have h2 : 0 ≤ (1 + 2 * (regLen d s : ℝ)) * M := by positivity
    calc _ ≤ (regLen d s : ℝ) * ((1 + 2 * regLen d s) * M) := mul_le_mul_of_nonneg_right h1 h2
      _ = _ := by unfold regConst; push_cast; ring


/-! ## Step 1b: the axial precision `K` is positive definite, with an explicit constant -/

/-- Extension by zero of a free-coordinate vector to all 1-form coordinates. -/
noncomputable def ext0 (y : FreeIdx d s N → ℝ) : AdjForm d s N → ℝ :=
  fun p => if h : IsFree p.1 then y ⟨p, h⟩ else 0

/-- Column restriction of the curl to the free coordinates. -/
noncomputable def curlFree : Matrix ((Site d s N × Fin d × Fin d) × Fin 3) (FreeIdx d s N) ℝ :=
  (curlMat (d := d) (s := s) (N := N)).submatrix id Subtype.val

theorem axialK_eq : (axialK (d := d) (s := s) (N := N)) =
    ((s : ℝ) ^ 2) • ((curlFree (d := d) (s := s) (N := N))ᵀ * curlFree) := by
  ext i j
  simp only [axialK, curlFree, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, id]

theorem curlFree_mulVec (y : FreeIdx d s N → ℝ) :
    (curlFree (d := d) (s := s) (N := N)) *ᵥ y = (curlMat (d := d) (s := s) (N := N)) *ᵥ ext0 y := by
  funext P
  simp only [Matrix.mulVec, dotProduct, curlFree, Matrix.submatrix_apply, id]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun p : AdjForm d s N => IsFree p.1)]
  have h0 : ∑ a : {a : AdjForm d s N // ¬ IsFree a.1}, curlMat P a.val * ext0 y a.val = 0 :=
    Finset.sum_eq_zero fun a _ => by simp [ext0, a.2]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [ext0, i.2]

/-- `⟨y, K y⟩ = s² ‖d(ext0 y)‖²`. -/
theorem axialK_quad (y : FreeIdx d s N → ℝ) :
    y ⬝ᵥ ((axialK (d := d) (s := s) (N := N)) *ᵥ y) =
      (s : ℝ) ^ 2 * ∑ P, ((curlMat (d := d) (s := s) (N := N)) *ᵥ ext0 y) P ^ 2 := by
  rw [axialK_eq, Matrix.smul_mulVec, dotProduct_smul, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, curlFree_mulVec, smul_eq_mul]
  simp [dotProduct, sq]

theorem curlMat_mulVec (A : AdjForm d s N → ℝ) (x : Site d s N) (μ ν : Fin d) (α : Fin 3) :
    ((curlMat (d := d) (s := s) (N := N)) *ᵥ A) ((x, μ, ν), α) =
      if μ < ν then A ((x, μ), α) + A ((x + unitVec μ, ν), α) - A ((x + unitVec ν, μ), α) -
        A ((x, ν), α) else 0 := by
  simp only [Matrix.mulVec, dotProduct, curlMat]
  split_ifs with h
  · simp only [h, and_true]
    rw [Fintype.sum_prod_type]
    simp only [ite_mul, zero_mul, add_mul, sub_mul, one_mul]
    simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq]
  · simp [h]


/-- Curl energy `S(y) = ∑_P (d ext0 y)_P²`, so that `⟨y, K y⟩ = s² S(y)`. -/
noncomputable def curlEnergy (y : FreeIdx d s N → ℝ) : ℝ :=
  ∑ P, ((curlMat (d := d) (s := s) (N := N)) *ᵥ ext0 y) P ^ 2

theorem curlEnergy_nonneg (y : FreeIdx d s N → ℝ) : 0 ≤ curlEnergy y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem abs_lcurl_le (y : FreeIdx d s N → ℝ) (α : Fin 3) (x : Site d s N) (κ μ : Fin d) :
    |lcurl (fun ℓ => ext0 y (ℓ, α)) x κ μ| ≤ Real.sqrt (curlEnergy y) := by
  have hentry : ∀ P, |((curlMat (d := d) (s := s) (N := N)) *ᵥ ext0 y) P| ≤
      Real.sqrt (curlEnergy y) := fun P =>
    Real.abs_le_sqrt (Finset.single_le_sum (f := fun P =>
      ((curlMat (d := d) (s := s) (N := N)) *ᵥ ext0 y) P ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ P))
  rcases lt_trichotomy κ μ with h | h | h
  · have := hentry ((x, κ, μ), α)
    rw [curlMat_mulVec, if_pos h] at this
    simpa [lcurl] using this
  · subst h; simp [lcurl, Real.sqrt_nonneg]
  · have := hentry ((x, μ, κ), α)
    rw [curlMat_mulVec, if_pos h] at this
    have e : lcurl (fun ℓ => ext0 y (ℓ, α)) x κ μ =
        -(ext0 y ((x, μ), α) + ext0 y ((x + unitVec μ, κ), α) - ext0 y ((x + unitVec κ, μ), α) -
          ext0 y ((x, κ), α)) := by simp only [lcurl]; ring
    rw [e, abs_neg]; exact this

/-- **Axial Poincaré inequality** (sup-norm form): every free coordinate is bounded by
`regConst d s · √S(y)`. -/
theorem abs_ext0_le (y : FreeIdx d s N → ℝ) (p : AdjForm d s N) :
    |ext0 y p| ≤ regConst d s * Real.sqrt (curlEnergy y) := by
  obtain ⟨ℓ, α⟩ := p
  refine lreg_global (fun ℓ => ext0 y (ℓ, α)) (fun ℓ hℓ => ?_) (fun qμ => ?_)
    (Real.sqrt_nonneg _) (abs_lcurl_le y α) ℓ
  · simp [ext0, IsFree, hℓ]
  · simp [ext0, IsFree, IsAx]

theorem sum_sq_le_curlEnergy (y : FreeIdx d s N → ℝ) :
    ∑ i, y i ^ 2 ≤ (Fintype.card (FreeIdx d s N) * (regConst d s : ℝ) ^ 2) * curlEnergy y := by
  have hi : ∀ i : FreeIdx d s N, y i ^ 2 ≤ (regConst d s : ℝ) ^ 2 * curlEnergy y := by
    intro i
    have h := abs_ext0_le y i.val
    have hy : ext0 y i.val = y i := by simp [ext0, i.2]
    rw [hy] at h
    have h0 : 0 ≤ (regConst d s : ℝ) * Real.sqrt (curlEnergy y) := by positivity
    have := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (curlEnergy_nonneg y)] at this
    exact this
  calc ∑ i, y i ^ 2 ≤ ∑ _i : FreeIdx d s N, (regConst d s : ℝ) ^ 2 * curlEnergy y :=
        Finset.sum_le_sum fun i _ => hi i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- The explicit axial coercivity constant `c(d,s,N) = s² / (|Free| · regConst(d,s)²)`. -/
noncomputable def axCoerc (d s N : ℕ) [NeZero s] [NeZero N] : ℝ :=
  (s : ℝ) ^ 2 / (Fintype.card (FreeIdx d s N) * (regConst d s : ℝ) ^ 2)

/-- **STEP 1 (coercivity of the axial precision, explicit constant):**
`c(d,s,N) ‖y‖² ≤ ⟨y, K y⟩`, `c = s²/(|Free| regConst²)`. -/
theorem axialK_coercive (y : FreeIdx d s N → ℝ) :
    axCoerc d s N * ∑ i, y i ^ 2 ≤ y ⬝ᵥ ((axialK (d := d) (s := s) (N := N)) *ᵥ y) := by
  rw [axialK_quad]
  have h := sum_sq_le_curlEnergy y
  set D := (Fintype.card (FreeIdx d s N) * (regConst d s : ℝ) ^ 2) with hD
  have hD0 : 0 ≤ D := by positivity
  unfold axCoerc
  rw [← hD]
  rcases hD0.eq_or_lt with h0 | h0
  · rw [← h0, div_zero, zero_mul]
    exact mul_nonneg (by positivity) (curlEnergy_nonneg y)
  · rw [div_mul_eq_mul_div, div_le_iff₀ h0]
    have hs : (0 : ℝ) ≤ (s : ℝ) ^ 2 := by positivity
    calc (s : ℝ) ^ 2 * ∑ i, y i ^ 2 ≤ (s : ℝ) ^ 2 * (D * curlEnergy y) :=
          mul_le_mul_of_nonneg_left h hs
      _ = _ := by unfold curlEnergy; ring

/-- **STEP 1 (positive definiteness, unconditional):** the axial precision `K = s² dᵀd` on the free
coordinates is positive definite for every `d, s, N`.  (A closed 1-form vanishing on the tree and
axis links vanishes: `lreg_global`.)  This discharges the guard `K_posDef`. -/
theorem axialK_posDef : (axialK (d := d) (s := s) (N := N)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos axialK_posSemidef.isHermitian fun y hy => ?_
  rw [star_trivial, axialK_quad]
  have hs : (0 : ℝ) < (s : ℝ) ^ 2 := by have := NeZero.pos s; positivity
  refine mul_pos hs (lt_of_le_of_ne (curlEnergy_nonneg y) fun h0 => hy ?_)
  have h := sum_sq_le_curlEnergy y
  rw [show curlEnergy y = 0 from h0.symm, mul_zero] at h
  funext i
  have : y i ^ 2 ≤ 0 := (Finset.single_le_sum (f := fun i => y i ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)).trans h
  simpa using pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg _))


omit [NeZero s] in
theorem regConst_pos (hs : 2 ≤ s) (hd : 2 ≤ d) : (3 : ℝ) ≤ regConst d s := by
  unfold regConst regLen
  have h1 : 1 ≤ (d - 1) * (s - 1) := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (by omega))
  have : 3 ≤ (d - 1) * (s - 1) * (1 + 2 * ((d - 1) * (s - 1))) := by nlinarith
  exact_mod_cast this

theorem card_freeIdx_pos (hs : 2 ≤ s) (hd : 2 ≤ d) : 0 < Fintype.card (FreeIdx d s N) := by
  obtain ⟨ℓ, hℓ⟩ := exists_free (N := N) hs hd
  exact Fintype.card_pos_iff.mpr ⟨⟨(ℓ, 0), hℓ⟩⟩

theorem axCoerc_pos (hs : 2 ≤ s) (hd : 2 ≤ d) : 0 < axCoerc d s N := by
  unfold axCoerc
  have := regConst_pos hs hd
  have := card_freeIdx_pos (N := N) hs hd
  have : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  positivity

/-- **Diagonal of the axial propagator**: `(K⁻¹)_{ii} ≤ 1/c(d,s,N)`. -/
theorem axialK_inv_diag_le (hs : 2 ≤ s) (hd : 2 ≤ d) (i : FreeIdx d s N) :
    (axialK (d := d) (s := s) (N := N))⁻¹ i i ≤ 1 / axCoerc d s N :=
  inv_diag_le_of_coercive _ ((Matrix.isUnit_iff_isUnit_det _).mp axialK_posDef.isUnit)
    (axCoerc_pos hs hd) (fun f => axialK_coercive f) i

/-- With a background in block-axial gauge the axial reference does not depend on `U` or `β`:
it is `N(0, K⁻¹)` on the free coordinates and `0` elsewhere. -/
theorem axRef_eq (U : Link d s N → SU2) (hU : ∀ ℓ, IsTree ℓ → U ℓ = 1) (β : ℝ) :
    axRef U β = Measure.map (embedFree 0) (multivariateGaussian 0 (axialK (d := d) (s := s) (N := N))⁻¹) := by
  have : embedFree (pinnedCoord U β) = embedFree (0 : AdjForm d s N → ℝ) := by
    funext y
    unfold embedFree
    congr 1
    funext p
    by_cases hp : IsFree p.1
    · simp [hp]
    · simp [hp, pinnedCoord_zero U hU β p hp]
  rw [axRef, this]

/-- The Gaussian mass outside the box `{∀ i, |y_i| ≤ p}` on the free coordinates. -/
noncomputable def refTail (d s N : ℕ) [NeZero s] [NeZero N] (p : ℝ) : ℝ :=
  ((multivariateGaussian 0 (axialK (d := d) (s := s) (N := N))⁻¹)
    {y : EuclideanSpace ℝ (FreeIdx d s N) | ∀ i, |y.ofLp i| ≤ p}ᶜ).toReal

theorem axRef_smallField_compl (U : Link d s N → SU2) (hU : ∀ ℓ, IsTree ℓ → U ℓ = 1) (β : ℝ)
    {p : ℝ} (hp : 0 ≤ p) :
    (axRef U β (smallField (d := d) (s := s) (N := N) p)ᶜ).toReal = refTail d s N p := by
  rw [axRef_eq U hU β, Measure.map_apply (measurable_embedFree _)
    (smallField_measurable p).compl, refTail]
  congr 2
  ext y
  simp only [Set.mem_preimage, Set.mem_compl_iff, smallField, Set.mem_setOf_eq, embedFree]
  constructor
  · intro h hall; refine h fun a => ?_
    by_cases ha : IsFree a.1
    · simp only [ha, dif_pos]; exact hall _
    · simp only [ha, dif_neg, not_false_eq_true, Pi.zero_apply, abs_zero]; exact hp
  · intro h hall; refine h fun i => ?_
    have := hall i.val
    simp only [i.2, dif_pos] at this
    exact this

/-- **`large_field_ref` for the axial reference, explicit**: `refTail p ≤ 2|Free| e^{−c p²/2}`. -/
theorem refTail_le (hs : 2 ≤ s) (hd : 2 ≤ d) {p : ℝ} (hp : 0 ≤ p) :
    refTail d s N p ≤
      2 * (Fintype.card (FreeIdx d s N) : ℝ) * Real.exp (-(p ^ 2 * axCoerc d s N / 2)) := by
  have hc := axCoerc_pos (N := N) hs hd
  have h := mvGauss_box_complement ((axialK (d := d) (s := s) (N := N))⁻¹)
    axialK_posDef.inv.posSemidef (σ2 := 1 / axCoerc d s N) (by positivity)
    (axialK_inv_diag_le hs hd) hp
  have e : p ^ 2 / (2 * (1 / axCoerc d s N)) = p ^ 2 * axCoerc d s N / 2 := by
    field_simp
  rw [e] at h
  exact h

/-- **The `εL` floor (sharp obstruction to the fixed-`p` conjecture).**  For `s, d ≥ 2` and every
`p`, the axial reference puts a strictly positive mass `refTail p` outside the small-field box, and
`refTail p` depends on neither `β` nor the background. -/
theorem refTail_pos (hs : 2 ≤ s) (hd : 2 ≤ d) (p : ℝ) : 0 < refTail d s N p := by
  obtain ⟨ℓ, hℓ⟩ := exists_free (N := N) hs hd
  set i0 : FreeIdx d s N := ⟨(ℓ, 0), hℓ⟩
  set G := multivariateGaussian 0 (axialK (d := d) (s := s) (N := N))⁻¹
  have hpd := (axialK_posDef (d := d) (s := s) (N := N)).inv
  have hmap : G.map (fun y : EuclideanSpace ℝ (FreeIdx d s N) => y.ofLp i0) =
      gaussianReal 0 ((axialK (d := d) (s := s) (N := N))⁻¹ i0 i0).toNNReal := by
    simpa [G] using (measurePreserving_eval_multivariateGaussian (μ := 0) hpd.posSemidef
      (i := i0)).map_eq
  have hv : ((axialK (d := d) (s := s) (N := N))⁻¹ i0 i0).toNNReal ≠ 0 := by
    simpa [Real.toNNReal_eq_zero, not_le] using hpd.diag_pos (i := i0)
  have hmeas : Measurable fun y : EuclideanSpace ℝ (FreeIdx d s N) => y.ofLp i0 := by fun_prop
  have hsub : (fun y : EuclideanSpace ℝ (FreeIdx d s N) => y.ofLp i0) ⁻¹' Set.Ioi |p| ⊆
      {y : EuclideanSpace ℝ (FreeIdx d s N) | ∀ i, |y.ofLp i| ≤ p}ᶜ := by
    intro y hy hall
    have h1 := hall i0
    simp only [Set.mem_preimage, Set.mem_Ioi] at hy
    have := le_abs_self (y.ofLp i0)
    have := le_abs_self p
    linarith
  have hI : gaussianReal 0 ((axialK (d := d) (s := s) (N := N))⁻¹ i0 i0).toNNReal (Set.Ioi |p|) ≠ 0 := by
    intro h0
    have := gaussianReal_absolutelyContinuous' 0 hv h0
    simp at this
  have hpos : 0 < G {y : EuclideanSpace ℝ (FreeIdx d s N) | ∀ i, |y.ofLp i| ≤ p}ᶜ := by
    refine lt_of_lt_of_le (pos_iff_ne_zero.mpr ?_) (measure_mono hsub)
    rwa [← Measure.map_apply hmeas measurableSet_Ioi, hmap]
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

/-- **No bridge has `εL` below the floor**: every `CoarseConditionedBridge U β p δ εL` with `p ≥ 0`
has `εL ≥ refTail p > 0`, a positive number independent of `β`.  Hence `εL(β) → 0` at FIXED `p`
is impossible; the correct target lets `p = p(β) → ∞`. -/
theorem CoarseConditionedBridge.refTail_le_εL {U : Link d s N → SU2} {β p δ εL : ℝ}
    (B : CoarseConditionedBridge U β p δ εL) (hp : 0 ≤ p) : refTail d s N p ≤ εL := by
  rw [← axRef_smallField_compl U B.tree_gauge β hp]
  exact B.cmp.large_field_ν


/-! ## Step 4: large field and chart failure for the EXACT law at the trivial background -/

/-- A configuration already in block-axial gauge (tree links `1`) has trivial gauge function. -/
theorem axG_of_tree (W : Link d s N → SU2) (hW : ∀ ℓ, IsTree ℓ → W ℓ = 1) (q : Block d N) :
    ∀ n (r : Cell d s), ∑ j, (r j).val = n → axG W q r = SU2.one := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro r hr
    rw [axG]
    split_ifs with h
    · have hlt := sum_cellPred r (firstNZ r h) Finset.univ (Finset.mem_univ _) (firstNZ_spec r h)
      rw [ih _ (by omega) _ rfl, hW _ (isTree_axG_step q r h)]
      exact SU2.one_mul _
    · rfl

theorem gaugeFix_of_tree (W : Link d s N → SU2) (hW : ∀ ℓ, IsTree ℓ → W ℓ = 1) :
    gaugeT (axGauge W) W = W := by
  have hg : ∀ x, axGauge W x = SU2.one := fun x => axG_of_tree W hW _ _ _ rfl
  funext ℓ
  simp only [gaugeT, hg]
  rw [SU2.one_mul, show SU2.inv SU2.one = SU2.one by ext <;> simp [SU2.inv, SU2.one], SU2.mul_one]

/-- `1 − ½tr U_p ≤ wilsonDev U` for every plaquette orientation. -/
theorem one_sub_halfTr_plaqT_le (W : Link d s N → SU2) (x : Site d s N) (κ μ : Fin d) :
    1 - SU2.halfTr (plaqT W x κ μ) ≤ wilsonDev W := by
  have hterm : ∀ μ ν : Fin d, μ < ν → 1 - SU2.halfTr (plaqT W x μ ν) ≤ wilsonDev W := by
    intro μ ν h
    unfold wilsonDev
    have h1 : (if μ < ν then 1 - SU2.halfTr (plaqT W x μ ν) else 0) ≤
        ∑ ν' : Fin d, (if μ < ν' then 1 - SU2.halfTr (plaqT W x μ ν') else 0) :=
      Finset.single_le_sum (f := fun ν' => if μ < ν' then 1 - SU2.halfTr (plaqT W x μ ν') else 0)
        (fun ν' _ => (wilsonDev_term_bounds W x μ ν').1) (Finset.mem_univ ν)
    have h2 : ∑ ν' : Fin d, (if μ < ν' then 1 - SU2.halfTr (plaqT W x μ ν') else 0) ≤
        ∑ μ' : Fin d, ∑ ν' : Fin d,
          (if μ' < ν' then 1 - SU2.halfTr (plaqT W x μ' ν') else 0) :=
      Finset.single_le_sum (f := fun μ' => ∑ ν' : Fin d,
          (if μ' < ν' then 1 - SU2.halfTr (plaqT W x μ' ν') else 0))
        (fun μ' _ => Finset.sum_nonneg fun ν' _ => (wilsonDev_term_bounds W x μ' ν').1)
        (Finset.mem_univ μ)
    have h3 : ∑ μ' : Fin d, ∑ ν' : Fin d,
          (if μ' < ν' then 1 - SU2.halfTr (plaqT W x μ' ν') else 0) ≤
        ∑ x', ∑ μ' : Fin d, ∑ ν' : Fin d,
          (if μ' < ν' then 1 - SU2.halfTr (plaqT W x' μ' ν') else 0) :=
      Finset.single_le_sum (f := fun x' => ∑ μ' : Fin d, ∑ ν' : Fin d,
          (if μ' < ν' then 1 - SU2.halfTr (plaqT W x' μ' ν') else 0))
        (fun x' _ => Finset.sum_nonneg fun μ' _ => Finset.sum_nonneg fun ν' _ =>
          (wilsonDev_term_bounds W x' μ' ν').1) (Finset.mem_univ x)
    rw [if_pos h] at h1
    linarith
  rcases lt_trichotomy κ μ with h | h | h
  · exact hterm κ μ h
  · subst h
    have : plaqT W x κ κ = SU2.one := by
      simp only [plaqT, BalabanStage4Regularity.mul_def, BalabanStage4Regularity.inv_def, BalabanStage4Regularity.one_def]; group
    rw [this]; simpa [SU2.halfTr, SU2.one] using wilsonDev_nonneg W
  · have hinv : plaqT W x κ μ = SU2.inv (plaqT W x μ κ) := by
      simp only [plaqT, BalabanStage4Regularity.mul_def, BalabanStage4Regularity.inv_def]; group
    rw [hinv]
    have : SU2.halfTr (SU2.inv (plaqT W x μ κ)) = SU2.halfTr (plaqT W x μ κ) := by
      simp [SU2.halfTr, SU2.inv]
    rw [this]; exact hterm μ κ h

theorem qd_plaqT_le (W : Link d s N → SU2) (x : Site d s N) (κ μ : Fin d) :
    qd (plaqT W x κ μ) SU2.one ≤ Real.sqrt (2 * wilsonDev W) := by
  rw [qd_one_eq]
  refine Real.sqrt_le_sqrt ?_
  have := one_sub_halfTr_plaqT_le W x κ μ
  simp only [chord]; simp only [SU2.halfTr] at this; linarith

/-- **Nonlinear regularity at trivial coarse field** (Stage 4 `balaban_regularity` with `εc = 0`):
if the tree links and the axis links of `W` are `1`, every link obeys
`‖W_ℓ − 1‖ ≤ regConst · √(2 wilsonDev W)`. -/
theorem qd_link_le_wilsonDev (W : Link d s N → SU2) (hT : ∀ ℓ, IsTree ℓ → W ℓ = 1)
    (hA : ∀ qμ, W (axLink qμ) = 1) (ℓ : Link d s N) :
    qd (W ℓ) SU2.one ≤ regConst d s * Real.sqrt (2 * wilsonDev W) := by
  have hV : ∀ (q : Block d N) (μ : Fin d), qd (coarseLink W q μ) SU2.one ≤ 0 := by
    intro q μ
    have := congrFun (coarseV_of_tree W hT) (q, μ)
    simp only [coarseV] at this
    rw [this, hA]; exact (qd_self _).le
  have h := balaban_regularity W (Real.sqrt_nonneg _) le_rfl (fun x κ μ => qd_plaqT_le W x κ μ) hV ℓ
  rw [gaugeFix_of_tree W hT, zero_add] at h
  exact h


/-- The trivial background (all links `1`); it is in block-axial gauge, with coarse field `1`. -/
def oneCfg : Link d s N → SU2 := fun _ => 1

theorem oneCfg_tree : ∀ ℓ : Link d s N, IsTree ℓ → oneCfg ℓ = 1 := fun _ _ => rfl

theorem coarseV_oneCfg : coarseV (oneCfg (d := d) (s := s) (N := N)) = fun _ => 1 := by
  rw [coarseV_of_tree _ oneCfg_tree]; rfl

theorem inv_one' : SU2.inv (1 : SU2) = 1 := by
  rw [← BalabanStage4Regularity.one_def]; ext <;> simp [SU2.inv, SU2.one]

omit [NeZero s] [NeZero N] in
theorem mul_inv_oneCfg (W : Link d s N → SU2) (ℓ : Link d s N) :
    SU2.mul (W ℓ) (SU2.inv (oneCfg ℓ)) = W ℓ := by
  simp only [oneCfg, inv_one']; rw [← BalabanStage4Regularity.one_def, SU2.mul_one]

theorem setAx_one_comb_tree (c : NT d s N → SU2) :
    ∀ ℓ, IsTree ℓ → setAx (fun _ => (1 : SU2)) (comb c) ℓ = 1 := setAx_comb_tree _ c

theorem setAx_one_comb_ax (c : NT d s N → SU2) :
    ∀ qμ, setAx (fun _ => (1 : SU2)) (comb c) (axLink qμ) = 1 := fun qμ => setAx_axLink _ _ qμ

/-- **Chart failure costs action**: a configuration with tree and axis links `1` and some link in
the closed lower hemisphere has `wilsonDev ≥ 1/regConst²`. -/
theorem wilsonDev_ge_of_lowerHemi (hs : 2 ≤ s) (hd : 2 ≤ d) (W : Link d s N → SU2)
    (hT : ∀ ℓ, IsTree ℓ → W ℓ = 1) (hA : ∀ qμ, W (axLink qμ) = 1)
    (hW : W ∈ lowerHemi (oneCfg (d := d) (s := s) (N := N))) :
    1 / (regConst d s : ℝ) ^ 2 ≤ wilsonDev W := by
  obtain ⟨ℓ, hℓ⟩ := hW
  rw [mul_inv_oneCfg] at hℓ
  have h := qd_link_le_wilsonDev W hT hA ℓ
  have hq : 2 ≤ qd (W ℓ) SU2.one ^ 2 := by rw [qd_one_sq]; simp only [chord]; linarith
  have hR := regConst_pos hs hd
  have hwd := wilsonDev_nonneg W
  have h2 := pow_le_pow_left₀ (qd_nonneg _ _) h 2
  rw [mul_pow, Real.sq_sqrt (by linarith)] at h2
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem chord_ge_of_ratio {a0 c T : ℝ} (ha0 : 0 < a0) (hn : c ^ 2 + a0 ^ 2 ≤ 1) (hT0 : 0 ≤ T)
    (hT1 : T ≤ 1) (hc : T * a0 ^ 2 < c ^ 2) : T / 2 ≤ 2 * (1 - a0) := by
  by_contra hcon
  push Not at hcon
  have ha1 : a0 ≤ 1 := by nlinarith [sq_nonneg c]
  have h34 : 3 / 4 ≤ a0 := by linarith
  have hc2 : c ^ 2 ≤ 2 * (1 - a0) := by nlinarith
  nlinarith

theorem chartInv_comp (q : SU2) (α : Fin 3) :
    ∃ c : ℝ, chartInv q α = c / q.a0 ∧ c ^ 2 + q.a0 ^ 2 ≤ 1 := by
  have h := q.norm_sq
  fin_cases α
  · exact ⟨q.a1, by simp [chartInv], by nlinarith [sq_nonneg q.a2, sq_nonneg q.a3]⟩
  · exact ⟨q.a2, by simp [chartInv], by nlinarith [sq_nonneg q.a1, sq_nonneg q.a3]⟩
  · exact ⟨q.a3, by simp [chartInv], by nlinarith [sq_nonneg q.a1, sq_nonneg q.a2]⟩

/-- **Large fluctuation coordinates cost action**: off the chart-failure event, a fluctuation
coordinate `|√β/s · chartInv(W_ℓ)_α| > p` (with `s²p² ≤ β`) forces
`wilsonDev W ≥ s²p² / (4 regConst² β)`. -/
theorem wilsonDev_ge_of_large (hs : 2 ≤ s) (hd : 2 ≤ d) {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p)
    (hpβ : (s : ℝ) ^ 2 * p ^ 2 ≤ β) (W : Link d s N → SU2)
    (hT : ∀ ℓ, IsTree ℓ → W ℓ = 1) (hA : ∀ qμ, W (axLink qμ) = 1)
    (hH : W ∉ lowerHemi (oneCfg (d := d) (s := s) (N := N)))
    (hL : fluctCoord oneCfg β W ∉ smallField (d := d) (s := s) (N := N) p) :
    (s : ℝ) ^ 2 * p ^ 2 / (4 * (regConst d s : ℝ) ^ 2 * β) ≤ wilsonDev W := by
  simp only [smallField, Set.mem_setOf_eq, not_forall, not_le] at hL
  obtain ⟨⟨ℓ, α⟩, hi⟩ := hL
  simp only [fluctCoord, mul_inv_oneCfg] at hi
  have ha0 : 0 < (W ℓ).a0 := by
    by_contra h0; push Not at h0
    exact hH ⟨ℓ, by rw [mul_inv_oneCfg]; exact h0⟩
  obtain ⟨c, hc, hn⟩ := chartInv_comp (W ℓ) α
  rw [hc] at hi
  have hsR : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  -- `p < (√β/s)|c|/a0`  ⇒  `(s²p²/β) a0² < c²`
  have hi' : p * (s * (W ℓ).a0) < Real.sqrt β * |c| := by
    have e : |Real.sqrt β / s * (c / (W ℓ).a0)| = Real.sqrt β * |c| / (s * (W ℓ).a0) := by
      rw [abs_mul, abs_div, abs_div, abs_of_pos hsβ, abs_of_pos hsR, abs_of_pos ha0]; ring
    rw [e, lt_div_iff₀ (by positivity)] at hi
    exact hi
  have hsq : (p * (s * (W ℓ).a0)) ^ 2 < (Real.sqrt β * |c|) ^ 2 :=
    pow_lt_pow_left₀ hi' (by positivity) (by norm_num)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hβ.le, sq_abs] at hsq
  set T := (s : ℝ) ^ 2 * p ^ 2 / β with hTdef
  have hT0 : 0 ≤ T := by positivity
  have hT1 : T ≤ 1 := by rw [hTdef, div_le_one hβ]; exact hpβ
  have hTc : T * (W ℓ).a0 ^ 2 < c ^ 2 := by
    rw [hTdef, div_mul_eq_mul_div, div_lt_iff₀ hβ]; nlinarith
  have hch := chord_ge_of_ratio ha0 hn hT0 hT1 hTc
  have h := qd_link_le_wilsonDev W hT hA ℓ
  have hq : T / 2 ≤ qd (W ℓ) SU2.one ^ 2 := by rw [qd_one_sq]; simp only [chord]; linarith
  have hR := regConst_pos hs hd
  have hwd := wilsonDev_nonneg W
  have h2 := pow_le_pow_left₀ (qd_nonneg _ _) h 2
  rw [mul_pow, Real.sq_sqrt (by linarith)] at h2
  have e2 : (s : ℝ) ^ 2 * p ^ 2 / (4 * (regConst d s : ℝ) ^ 2 * β) = T / (4 * (regConst d s : ℝ) ^ 2) := by
    rw [hTdef]; field_simp
  rw [e2, div_le_iff₀ (by positivity)]
  nlinarith


/-- **Conditional mass of an action-costly event.**  If every configuration of the fibre
`setAx v (comb c)` lying in `E` has `wilsonDev ≥ θ`, then `κ_β(v)(E) ≤ e^{−βθ} / Z(v)`. -/
theorem condLaw5_le_of_wilsonDev {β : ℝ} (hβ : 0 ≤ β) (v : Block d N × Fin d → SU2)
    {E : Set (Link d s N → SU2)} (hE : MeasurableSet E) (θ : ℝ)
    (hθ : ∀ c : NT d s N → SU2, setAx v (comb c) ∈ E → θ ≤ wilsonDev (setAx v (comb c))) :
    (condLaw5 β v E).toReal ≤ Real.exp (-(β * θ)) / (condZ (d := d) (s := s) (N := N) β v).toReal := by
  have hZ := condZ_ne (d := d) (s := s) (N := N) β v
  have h1 : condLaw5 β v E ≤ (condZ (d := d) (s := s) (N := N) β v)⁻¹ *
      ENNReal.ofReal (Real.exp (-(β * θ))) := by
    rw [← lintegral_indicator_one hE, lintegral_condLaw5 β v _ (measurable_one.indicator hE)]
    refine mul_le_mul_right (le_trans (lintegral_mono (g := fun _ => ENNReal.ofReal
      (Real.exp (-(β * θ)))) fun c => ?_) ?_) _
    · by_cases hc : setAx v (comb c) ∈ E
      · rw [Set.indicator_of_mem hc, Pi.one_apply, mul_one, boltz]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have := hθ c hc
        nlinarith
      · rw [Set.indicator_of_notMem hc, mul_zero]; exact zero_le
    · rw [lintegral_const, measure_univ, mul_one]
  have hne : (condZ (d := d) (s := s) (N := N) β v)⁻¹ * ENNReal.ofReal (Real.exp (-(β * θ))) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hZ.1) ENNReal.ofReal_ne_top
  refine (ENNReal.toReal_mono hne h1).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (Real.exp_pos _).le, div_eq_inv_mul]

open MathIR.YM.BalabanSmallFieldHaarBallVolume MathIR.YM.BalabanBackgroundFieldFluctuationRG in
theorem su2DistSq_one_eq (u : SU2) : su2DistSq u 1 = qd u SU2.one ^ 2 := by
  rw [qd_sq, su2DistSq, Fin.sum_univ_four]
  simp [SU2.toVec4, ← BalabanStage4Regularity.one_def, SU2.one]

theorem qd_mul_one_le (a b : SU2) :
    qd (SU2.mul a b) SU2.one ≤ qd a SU2.one + qd b SU2.one := by
  have h := qd_triangle (SU2.mul a b) (SU2.mul a SU2.one) SU2.one
  rwa [qd_mul_left, SU2.mul_one, add_comm] at h

omit [NeZero s] [NeZero N] in
theorem qd_plaqT_le_sum (W : Link d s N → SU2) (x : Site d s N) (μ ν : Fin d) :
    qd (plaqT W x μ ν) SU2.one ≤ qd (W (x, μ)) SU2.one + qd (W (x + unitVec μ, ν)) SU2.one +
      qd (W (x + unitVec ν, μ)) SU2.one + qd (W (x, ν)) SU2.one := by
  unfold plaqT
  have h1 := qd_mul_one_le (SU2.mul (SU2.mul (W (x, μ)) (W (x + unitVec μ, ν)))
    (SU2.inv (W (x + unitVec ν, μ)))) (SU2.inv (W (x, ν)))
  have h2 := qd_mul_one_le (SU2.mul (W (x, μ)) (W (x + unitVec μ, ν)))
    (SU2.inv (W (x + unitVec ν, μ)))
  have h3 := qd_mul_one_le (W (x, μ)) (W (x + unitVec μ, ν))
  rw [qd_inv_one] at h1 h2
  linarith

/-- **Lower bound on the conditional partition function at trivial coarse field** (small-field
ball of radius `δ` per free coordinate): `Z(1) ≥ e^{−8βδ²|Λ|d²} · (⌈4/δ⌉+1)^{−4|NT|}`. -/
theorem condZ_one_ge {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) :
    Real.exp (-(β * (8 * δ ^ 2 * ((Fintype.card (Site d s N) : ℝ) * d * d)))) *
        (1 / ((Nat.ceil (4 / δ) + 1 : ℝ) ^ 4)) ^ Fintype.card (NT d s N) ≤
      (condZ (d := d) (s := s) (N := N) β (fun _ => 1)).toReal := by
  open MathIR.YM.BalabanSmallFieldHaarBallVolume in
  set B := 8 * δ ^ 2 * ((Fintype.card (Site d s N) : ℝ) * d * d) with hB
  have hball := prodHaar_configBall_ge (NT d s N) hδ
  -- on the ball every link is within `δ` of `1`, hence every plaquette within `4δ`
  have hpt : ∀ c ∈ configBall (NT d s N) δ,
      ENNReal.ofReal (Real.exp (-(β * B))) ≤ boltz β (setAx (fun _ => (1 : SU2)) (comb c)) := by
    intro c hc
    set W := setAx (fun _ => (1 : SU2)) (comb c) with hWdef
    have hlink : ∀ ℓ, qd (W ℓ) SU2.one ≤ δ := by
      intro ℓ
      by_cases hx : IsAx ℓ
      · obtain ⟨qμ, rfl⟩ := hx
        rw [hWdef, setAx_one_comb_ax c qμ, ← BalabanStage4Regularity.one_def, qd_self]; exact hδ.le
      · by_cases ht : IsTree ℓ
        · rw [hWdef, setAx_one_comb_tree c ℓ ht, ← BalabanStage4Regularity.one_def, qd_self]; exact hδ.le
        · have hW : W ℓ = c ⟨ℓ, ht⟩ := by
            simp only [W]; rw [setAx_of_not _ _ hx, comb_nt _ ht]
          rw [hW]
          have := (mem_configBall_iff δ c).mp hc ⟨ℓ, ht⟩
          rw [mem_su2Ball_iff, su2DistSq_one_eq] at this
          exact (pow_le_pow_iff_left₀ (qd_nonneg _ _) hδ.le (by norm_num)).mp this
    have hwd : wilsonDev W ≤ B := by
      unfold wilsonDev
      calc _ ≤ ∑ _x : Site d s N, ∑ _μ : Fin d, ∑ _ν : Fin d, 8 * δ ^ 2 := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun μ _ =>
              Finset.sum_le_sum fun ν _ => ?_
            split_ifs
            · have hq := qd_plaqT_le_sum W x μ ν
              have h4 : qd (plaqT W x μ ν) SU2.one ≤ 4 * δ := by
                linarith [hlink (x, μ), hlink (x + unitVec μ, ν), hlink (x + unitVec ν, μ),
                  hlink (x, ν)]
              have h16 := pow_le_pow_left₀ (qd_nonneg _ _) h4 2
              rw [qd_one_sq] at h16
              simp only [chord] at h16; simp only [SU2.halfTr]; nlinarith
            · positivity
        _ = B := by rw [hB]; simp [Finset.sum_const, Finset.card_univ]; ring
    rw [boltz]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
  have hZ := condZ_ne (d := d) (s := s) (N := N) β (fun _ => 1)
  have hmeas := measurableSet_configBall (NT d s N) δ
  have hle : ENNReal.ofReal (Real.exp (-(β * B))) * prodHaar (NT d s N) (configBall (NT d s N) δ) ≤
      condZ (d := d) (s := s) (N := N) β (fun _ => 1) := by
    rw [condZ_eq, ← lintegral_indicator_const hmeas]
    refine lintegral_mono fun c => ?_
    by_cases hc : c ∈ configBall (NT d s N) δ
    · rw [Set.indicator_of_mem hc]; exact hpt c hc
    · rw [Set.indicator_of_notMem hc]; exact zero_le
  have h2 := ENNReal.toReal_mono hZ.2 hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h2
  refine le_trans ?_ h2
  exact mul_le_mul_of_nonneg_left hball (Real.exp_pos _).le


/-- Explicit lower bound for `Z(1)` at `δ = β^{−1/2}`:
`Zlow β = e^{−8|Λ|d²} · (⌈4√β⌉ + 1)^{−4|NT|}`. -/
noncomputable def Zlow (d s N : ℕ) [NeZero s] [NeZero N] (β : ℝ) : ℝ :=
  Real.exp (-(8 * ((Fintype.card (Site d s N) : ℝ) * d * d))) *
    (1 / ((Nat.ceil (4 * Real.sqrt β) + 1 : ℝ) ^ 4)) ^ Fintype.card (NT d s N)

theorem Zlow_pos (β : ℝ) : 0 < Zlow d s N β := by unfold Zlow; positivity

theorem Zlow_le_condZ {β : ℝ} (hβ : 0 < β) :
    Zlow d s N β ≤ (condZ (d := d) (s := s) (N := N) β (fun _ => 1)).toReal := by
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have h := condZ_one_ge (d := d) (s := s) (N := N) hβ.le (one_div_pos.mpr hsβ)
  have e1 : β * (8 * (1 / Real.sqrt β) ^ 2 * ((Fintype.card (Site d s N) : ℝ) * d * d)) =
      8 * ((Fintype.card (Site d s N) : ℝ) * d * d) := by
    rw [div_pow, Real.sq_sqrt hβ.le]; field_simp
  have e2 : 4 / (1 / Real.sqrt β) = 4 * Real.sqrt β := by field_simp
  rw [e1, e2] at h
  exact h

/-- Chart-failure bound `εH(β) = e^{−β/regConst²} / Zlow β`. -/
noncomputable def epsHemi (d s N : ℕ) [NeZero s] [NeZero N] (β : ℝ) : ℝ :=
  Real.exp (-(β / (regConst d s : ℝ) ^ 2)) / Zlow d s N β

/-- Large-field bound for the exact law `εX(β,p) = e^{−s²p²/(4 regConst²)} / Zlow β`. -/
noncomputable def epsLargeExact (d s N : ℕ) [NeZero s] [NeZero N] (β p : ℝ) : ℝ :=
  Real.exp (-((s : ℝ) ^ 2 * p ^ 2 / (4 * (regConst d s : ℝ) ^ 2))) / Zlow d s N β

/-- **STEP 4a (`hemi`, kernel-checked):** at the trivial background, the exact conditional law puts
mass `≤ e^{−β/regConst²} / Zlow β` on the chart-failure event. -/
theorem hemi_le (hs : 2 ≤ s) (hd : 2 ≤ d) {β : ℝ} (hβ : 0 < β) :
    (condLaw5 (s := s) β (coarseV (oneCfg (d := d) (s := s) (N := N))) (lowerHemi oneCfg)).toReal ≤
      epsHemi d s N β := by
  rw [coarseV_oneCfg]
  have hR := regConst_pos hs hd
  refine (condLaw5_le_of_wilsonDev hβ.le _ (measurableSet_lowerHemi _) (1 / (regConst d s : ℝ) ^ 2)
    fun c hc => wilsonDev_ge_of_lowerHemi hs hd _ (setAx_one_comb_tree c)
      (setAx_one_comb_ax c) hc).trans ?_
  unfold epsHemi
  rw [show β * (1 / (regConst d s : ℝ) ^ 2) = β / (regConst d s : ℝ) ^ 2 by ring]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (Zlow_pos β) (Zlow_le_condZ hβ)

/-- **STEP 4b (`large_field_μ`, kernel-checked):** at the trivial background, with `s²p² ≤ β`, the
pushforward of the exact conditional law puts mass `≤ e^{−s²p²/(4 regConst²)} / Zlow β` outside the
small-field box. -/
theorem largeField_exact_le (hs : 2 ≤ s) (hd : 2 ≤ d) {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p)
    (hpβ : (s : ℝ) ^ 2 * p ^ 2 ≤ β) :
    (stage5FluctLaw (oneCfg (d := d) (s := s) (N := N)) β (smallField p)ᶜ).toReal ≤
      epsLargeExact d s N β p := by
  have hR := regConst_pos hs hd
  have hS := (smallField_measurable (d := d) (s := s) (N := N) p).compl
  rw [stage5FluctLaw, Measure.map_apply (measurable_fluctCoord _ β) hS, coarseV_oneCfg]
  set θ := (s : ℝ) ^ 2 * p ^ 2 / (4 * (regConst d s : ℝ) ^ 2 * β) with hθ
  refine (condLaw5_le_of_wilsonDev hβ.le _ (measurable_fluctCoord _ β hS) θ fun c hc => ?_).trans ?_
  · by_cases hH : setAx (fun _ => (1 : SU2)) (comb c) ∈ lowerHemi (oneCfg (d := d) (s := s) (N := N))
    · refine le_trans ?_ (wilsonDev_ge_of_lowerHemi hs hd _ (setAx_one_comb_tree c)
        (setAx_one_comb_ax c) hH)
      rw [hθ, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · exact wilsonDev_ge_of_large hs hd hβ hp hpβ _ (setAx_one_comb_tree c) (setAx_one_comb_ax c)
        hH hc
  · unfold epsLargeExact
    rw [show β * θ = (s : ℝ) ^ 2 * p ^ 2 / (4 * (regConst d s : ℝ) ^ 2) by
      rw [hθ]; field_simp]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (Zlow_pos β) (Zlow_le_condZ hβ)

/-- Reference large-field bound `2|Free| e^{−c p²/2}` (Step 1). -/
noncomputable def epsLargeRef (d s N : ℕ) [NeZero s] [NeZero N] (p : ℝ) : ℝ :=
  2 * (Fintype.card (FreeIdx d s N) : ℝ) * Real.exp (-(p ^ 2 * axCoerc d s N / 2))

/-- **The explicit `εL(β,p)` of Stage 6**: the largest of the three discharged masses. -/
noncomputable def eps6 (d s N : ℕ) [NeZero s] [NeZero N] (β p : ℝ) : ℝ :=
  max (epsHemi d s N β) (max (epsLargeExact d s N β p) (epsLargeRef d s N p))

/-- **What is left of the bridge: the exact density estimate on the small-field box.**  The exact
fluctuation law at the trivial background is absolutely continuous w.r.t. the axial Gaussian
with density `w`, and on the box `w = r e^{−V}` with `|V| ≤ δ`.  Every other field of
`CoarseConditionedBridge` is discharged in Stage 6 (`coarseConditionedBridge_of_density`). -/
structure ExactAxialDensity (d s N : ℕ) [NeZero s] [NeZero N] (β p δ : ℝ) where
  w : EuclideanSpace ℝ (AdjForm d s N) → ℝ
  w_meas : Measurable w
  w_nonneg : ∀ x, 0 ≤ w x
  density : stage5FluctLaw (oneCfg (d := d) (s := s) (N := N)) β =
    (axRef oneCfg β).withDensity fun x => ENNReal.ofReal (w x)
  r : ℝ
  V : EuclideanSpace ℝ (AdjForm d s N) → ℝ
  small_field : ∀ x ∈ smallField (d := d) (s := s) (N := N) p, w x = r * Real.exp (-V x)
  quad_approx : ∀ x ∈ smallField (d := d) (s := s) (N := N) p, |V x| ≤ δ

/-- **STEP 5 (assembly, conditional on the density estimate only).**  For `s, d ≥ 2`, `β > 0`,
`0 ≤ p`, `s²p² ≤ β`: an `ExactAxialDensity β p δ` yields a genuine
`CoarseConditionedBridge oneCfg β p δ (eps6 β p)`.  The guards `K_posDef` (Step 1), `tree_gauge`,
`hemi` (Step 4a), `large_field_μ` (Step 4b) and `large_field_ν` (Step 1) are all theorems. -/
noncomputable def coarseConditionedBridge_of_density (hs : 2 ≤ s) (hd : 2 ≤ d) {β p δ : ℝ}
    (hβ : 0 < β) (hp : 0 ≤ p) (hpβ : (s : ℝ) ^ 2 * p ^ 2 ≤ β)
    (D : ExactAxialDensity d s N β p δ) :
    CoarseConditionedBridge (oneCfg (d := d) (s := s) (N := N)) β p δ (eps6 d s N β p) where
  β_pos := hβ
  K_posDef := axialK_posDef
  tree_gauge := oneCfg_tree
  hemi := (hemi_le hs hd hβ).trans (le_max_left _ _)
  cmp :=
    { w := D.w
      w_meas := D.w_meas
      w_nonneg := D.w_nonneg
      density := D.density
      Ω_meas := smallField_measurable p
      r := D.r
      V := D.V
      small_field := D.small_field
      quad_approx := D.quad_approx
      large_field_μ := (largeField_exact_le hs hd hβ hp hpβ).trans
        ((le_max_left _ _).trans (le_max_right _ _))
      large_field_ν := by
        rw [axRef_smallField_compl _ oneCfg_tree β hp]
        exact (refTail_le hs hd hp).trans ((le_max_right _ _).trans (le_max_right _ _)) }


/-! ## `εL → 0` along `p(β) = β^{1/8}` (kernel-checked) -/

open Filter Topology in
theorem tendsto_pow_mul_exp_neg_mul (m : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => x ^ m * Real.exp (-(a * x))) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
    (tendsto_id.const_mul_atTop ha)
  have h2 := h.const_mul ((a ^ m)⁻¹)
  rw [mul_zero] at h2
  refine h2.congr fun x => ?_
  simp only [Function.comp, id]
  rw [mul_pow]; field_simp

theorem sqrt_eq_quarter_sq {β : ℝ} (hβ : 0 ≤ β) : Real.sqrt β = (β ^ (1 / 4 : ℝ)) ^ 2 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hβ]; norm_num

theorem inv_Zlow_le {β : ℝ} (hβ : 1 ≤ β) :
    1 / Zlow d s N β ≤ Real.exp (8 * ((Fintype.card (Site d s N) : ℝ) * d * d)) *
      ((6 : ℝ) ^ 4) ^ Fintype.card (NT d s N) *
        (β ^ (1 / 4 : ℝ)) ^ (8 * Fintype.card (NT d s N)) := by
  have hsq : 1 ≤ Real.sqrt β := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hβ
  have hX : (Nat.ceil (4 * Real.sqrt β) + 1 : ℝ) ≤ 6 * Real.sqrt β := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 * Real.sqrt β by positivity)
    linarith
  have hX0 : (0 : ℝ) < Nat.ceil (4 * Real.sqrt β) + 1 := by positivity
  unfold Zlow
  rw [one_div, mul_inv, ← Real.exp_neg, neg_neg, ← inv_pow, one_div, inv_inv]
  rw [mul_assoc (Real.exp _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [pow_mul, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [show (β ^ (1 / 4 : ℝ)) ^ 8 = ((β ^ (1 / 4 : ℝ)) ^ 2) ^ 4 by ring,
    ← sqrt_eq_quarter_sq (by linarith), ← mul_pow]
  exact pow_le_pow_left₀ hX0.le hX 4

open Filter Topology in
/-- Each bound of the form `A · e^{−a β^{1/4}} / Zlow β` tends to `0` as `β → ∞`. -/
theorem tendsto_exp_div_Zlow {a A : ℝ} (ha : 0 < a) :
    Tendsto (fun β : ℝ => A * Real.exp (-(a * β ^ (1 / 4 : ℝ))) / Zlow d s N β) atTop (𝓝 0) := by
  set m := 8 * Fintype.card (NT d s N)
  set C := Real.exp (8 * ((Fintype.card (Site d s N) : ℝ) * d * d)) *
      ((6 : ℝ) ^ 4) ^ Fintype.card (NT d s N)
  have hx : Tendsto (fun β : ℝ => β ^ (1 / 4 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  have hg : Tendsto (fun β : ℝ => |A| * C * ((β ^ (1 / 4 : ℝ)) ^ m *
      Real.exp (-(a * β ^ (1 / 4 : ℝ))))) atTop (𝓝 0) := by
    have := ((tendsto_pow_mul_exp_neg_mul m ha).comp hx).const_mul (|A| * C)
    rw [mul_zero] at this; exact this
  have hg' : Tendsto (fun β : ℝ => -(|A| * C * ((β ^ (1 / 4 : ℝ)) ^ m *
      Real.exp (-(a * β ^ (1 / 4 : ℝ)))))) atTop (𝓝 0) := by
    simpa using hg.neg
  have hbound : ∀ᶠ β : ℝ in atTop, |A * Real.exp (-(a * β ^ (1 / 4 : ℝ))) / Zlow d s N β| ≤
      |A| * C * ((β ^ (1 / 4 : ℝ)) ^ m * Real.exp (-(a * β ^ (1 / 4 : ℝ)))) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
    have hZ := Zlow_pos (d := d) (s := s) (N := N) β
    rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hZ, div_eq_mul_one_div]
    have := inv_Zlow_le (d := d) (s := s) (N := N) hβ
    calc |A| * Real.exp (-(a * β ^ (1 / 4 : ℝ))) * (1 / Zlow d s N β)
        ≤ |A| * Real.exp (-(a * β ^ (1 / 4 : ℝ))) * (C * (β ^ (1 / 4 : ℝ)) ^ m) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg' hg ?_ ?_
  · filter_upwards [hbound] with β hβ; exact neg_le_of_abs_le hβ
  · filter_upwards [hbound] with β hβ; exact le_of_abs_le hβ

open Filter Topology in
/-- **`εL(β) → 0` along `p(β) = β^{1/8}`** (kernel-checked; `s, d ≥ 2`, fixed `N`).  Together with
`refTail_le_εL` (no bridge has `εL → 0` at fixed `p`) this is the corrected form of the Stage 5
conjecture for the large-field parameter. -/
theorem tendsto_eps6 (hs : 2 ≤ s) (hd : 2 ≤ d) :
    Tendsto (fun β : ℝ => eps6 d s N β (β ^ (1 / 8 : ℝ))) atTop (𝓝 0) := by
  have hR := regConst_pos hs hd
  have hc := axCoerc_pos (N := N) hs hd
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hp2 : ∀ β : ℝ, 0 ≤ β → (β ^ (1 / 8 : ℝ)) ^ 2 = β ^ (1 / 4 : ℝ) := fun β hβ => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ]; norm_num
  -- the chart-failure term, dominated using `β ≥ β^{1/4}`
  have h1 : Tendsto (fun β : ℝ => epsHemi d s N β) atTop (𝓝 0) := by
    have hT := tendsto_exp_div_Zlow (d := d) (s := s) (N := N) (A := 1)
      (show 0 < 1 / (regConst d s : ℝ) ^ 2 by positivity)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT ?_ ?_
    · filter_upwards with β
      unfold epsHemi; exact div_nonneg (Real.exp_pos _).le (Zlow_pos β).le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
      unfold epsHemi
      rw [one_mul]
      refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Zlow_pos β).le
      have : β ^ (1 / 4 : ℝ) ≤ β := Real.rpow_le_self_of_one_le hβ (by norm_num)
      rw [neg_le_neg_iff, div_eq_mul_one_div β, mul_comm β]
      exact mul_le_mul_of_nonneg_left this (by positivity)
  have h2 : Tendsto (fun β : ℝ => epsLargeExact d s N β (β ^ (1 / 8 : ℝ))) atTop (𝓝 0) := by
    have hT := tendsto_exp_div_Zlow (d := d) (s := s) (N := N) (A := 1)
      (show 0 < (s : ℝ) ^ 2 / (4 * (regConst d s : ℝ) ^ 2) by positivity)
    refine hT.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with β hβ
    unfold epsLargeExact
    rw [hp2 β hβ, one_mul]; congr 2; ring
  have h3 : Tendsto (fun β : ℝ => epsLargeRef d s N (β ^ (1 / 8 : ℝ))) atTop (𝓝 0) := by
    have hx : Tendsto (fun β : ℝ => β ^ (1 / 4 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
    have := ((tendsto_pow_mul_exp_neg_mul 0 (show 0 < axCoerc d s N / 2 by positivity)).comp
      hx).const_mul (2 * (Fintype.card (FreeIdx d s N) : ℝ))
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with β hβ
    unfold epsLargeRef
    simp only [Function.comp, pow_zero, one_mul]
    rw [hp2 β hβ]; congr 2; ring
  have := h1.max (h2.max h3)
  rw [max_self, max_self] at this
  exact this

omit [NeZero s] in
open Filter in
/-- The side condition `144 s² p(β)² ≤ β` (hence `s²p² ≤ β`) holds for all large `β`. -/
theorem eventually_spβ :
    ∀ᶠ β : ℝ in atTop, 144 * ((s : ℝ) ^ 2 * (β ^ (1 / 8 : ℝ)) ^ 2) ≤ β := by
  filter_upwards [eventually_ge_atTop ((144 * (s : ℝ) ^ 2) ^ 2), eventually_ge_atTop (1 : ℝ)]
    with β hβ hβ1
  have hβ0 : 0 ≤ β := by linarith
  rw [show (β ^ (1 / 8 : ℝ)) ^ 2 = β ^ (1 / 4 : ℝ) by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ0]; norm_num]
  have h1 : 144 * (s : ℝ) ^ 2 ≤ β ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, show 144 * (s : ℝ) ^ 2 = Real.sqrt ((144 * (s : ℝ) ^ 2) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt hβ
  have h2 : β ^ (1 / 2 : ℝ) * β ^ (1 / 4 : ℝ) ≤ β := by
    rw [← Real.rpow_add (by linarith)]
    calc β ^ (1 / 2 + 1 / 4 : ℝ) ≤ β ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
      _ = β := Real.rpow_one β
  have h3 : 0 ≤ β ^ (1 / 4 : ℝ) := Real.rpow_nonneg hβ0 _
  nlinarith

open Filter in
/-- **HEADLINE (Stage 6).**  For `s, d ≥ 2` and fixed `N`: for all large `β`, with
`p(β) = β^{1/8}`, every exact density estimate `ExactAxialDensity β p(β) δ` yields a genuine
`CoarseConditionedBridge oneCfg β p(β) δ (eps6 β p(β))`, and `eps6 β p(β) → 0`
(`tendsto_eps6`).  The only unproved input is the density estimate itself.  The theorem accepts
ANY `δ`: nothing here links `delta6` (a candidate δ, [conjecture], excluding `δ_fold`) to the `δ`
of `ExactAxialDensity`, and no theorem provides an `ExactAxialDensity` at that δ. -/
theorem stage6_bridge_eventually (hs : 2 ≤ s) (hd : 2 ≤ d) :
    ∀ᶠ β : ℝ in atTop, ∀ δ : ℝ, ExactAxialDensity d s N β (β ^ (1 / 8 : ℝ)) δ →
      Nonempty (CoarseConditionedBridge (oneCfg (d := d) (s := s) (N := N)) β (β ^ (1 / 8 : ℝ)) δ
        (eps6 d s N β (β ^ (1 / 8 : ℝ)))) := by
  filter_upwards [eventually_spβ (s := s), eventually_gt_atTop (0 : ℝ)] with β hspβ hβ
  intro δ D
  have hp : 0 ≤ β ^ (1 / 8 : ℝ) := Real.rpow_nonneg hβ.le _
  have hsq : 0 ≤ (s : ℝ) ^ 2 * (β ^ (1 / 8 : ℝ)) ^ 2 := by positivity
  exact ⟨coarseConditionedBridge_of_density hs hd hβ hp (by linarith) D⟩

/-! ## Step 3: third-order Taylor bound (Wilson part of `quad_approx`) -/

/-- Gnomonic normaliser `n(v) = √(1 + |v|²)`. -/
noncomputable def gnorm (v : Fin 3 → ℝ) : ℝ := Real.sqrt (1 + ∑ α, v α ^ 2)

def dot3 (x y : Fin 3 → ℝ) : ℝ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2

/-- `(x × y) · z` (this file's quaternion convention puts `−x×y` in the product). -/
def det3 (x y z : Fin 3 → ℝ) : ℝ :=
  (x 1 * y 2 - x 2 * y 1) * z 0 + (x 2 * y 0 - x 0 * y 2) * z 1 + (x 0 * y 1 - x 1 * y 0) * z 2

/-- Quartic part `(w₁·w₂)(w₃·w₄) − (w₁×w₂)·(w₃×w₄)`. -/
def quart4 (w1 w2 w3 w4 : Fin 3 → ℝ) : ℝ :=
  dot3 w1 w2 * dot3 w3 w4 -
    ((w1 1 * w2 2 - w1 2 * w2 1) * (w3 1 * w4 2 - w3 2 * w4 1) +
     (w1 2 * w2 0 - w1 0 * w2 2) * (w3 2 * w4 0 - w3 0 * w4 2) +
     (w1 0 * w2 1 - w1 1 * w2 0) * (w3 0 * w4 1 - w3 1 * w4 0))

/-- Real part of `(1,w₁)(1,w₂)(1,w₃)(1,w₄)`, expanded by degree. -/
def re4 (w1 w2 w3 w4 : Fin 3 → ℝ) : ℝ :=
  1 - (dot3 w1 w2 + dot3 w1 w3 + dot3 w1 w4 + dot3 w2 w3 + dot3 w2 w4 + dot3 w3 w4)
    + (det3 w1 w2 w3 + det3 w1 w2 w4 + det3 w1 w3 w4 + det3 w2 w3 w4)
    + quart4 w1 w2 w3 w4

theorem gnorm_pos (v : Fin 3 → ℝ) : 0 < gnorm v := Real.sqrt_pos.mpr (by positivity)

/-- **Exact gnomonic plaquette identity.**  With `w = (a, b, −c, −e)`:
`a0(Q(a) Q(b) Q(c)⁻¹ Q(e)⁻¹) · n(a)n(b)n(c)n(e) = re4 w` (degree decomposition
`1 − ∑_{i<j} wᵢ·wⱼ + ∑_{i<j<k} det(wᵢ,wⱼ,wₖ) + quartic`). -/
theorem plaq_chart_a0 (a b c e : Fin 3 → ℝ) :
    (SU2.mul (SU2.mul (SU2.mul (chartQ a) (chartQ b)) (SU2.inv (chartQ c))) (SU2.inv (chartQ e))).a0 *
      (gnorm a * gnorm b * gnorm c * gnorm e) = re4 a b (-c) (-e) := by
  have ha := gnorm_pos a; have hb := gnorm_pos b; have hc := gnorm_pos c; have he := gnorm_pos e
  unfold gnorm at *
  simp only [SU2.mul, SU2.inv, chartQ]
  field_simp
  simp only [re4, dot3, det3, quart4, Pi.neg_apply]
  ring


/-! ### Third-order Taylor bound for one plaquette -/

theorem abs_mul_le_sq {x y η : ℝ} (hx : |x| ≤ η) (hy : |y| ≤ η) : |x * y| ≤ η ^ 2 := by
  rw [abs_mul, sq]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem abs_mul3_le {x y z η : ℝ} (hx : |x| ≤ η) (hy : |y| ≤ η) (hz : |z| ≤ η) :
    |x * y * z| ≤ η ^ 3 := by
  rw [abs_mul, pow_succ]
  exact mul_le_mul (abs_mul_le_sq hx hy) hz (abs_nonneg _) (sq_nonneg _)

theorem abs_det3_le {x y z : Fin 3 → ℝ} {η : ℝ} (hx : ∀ α, |x α| ≤ η) (hy : ∀ α, |y α| ≤ η)
    (hz : ∀ α, |z α| ≤ η) : |det3 x y z| ≤ 6 * η ^ 3 := by
  unfold det3
  have h := fun i j k => abs_mul3_le (hx i) (hy j) (hz k)
  have e : (x 1 * y 2 - x 2 * y 1) * z 0 + (x 2 * y 0 - x 0 * y 2) * z 1 + (x 0 * y 1 - x 1 * y 0) * z 2
      = x 1 * y 2 * z 0 - x 2 * y 1 * z 0 + x 2 * y 0 * z 1 - x 0 * y 2 * z 1 + x 0 * y 1 * z 2
        - x 1 * y 0 * z 2 := by ring
  rw [e]
  have t1 := h 1 2 0; have t2 := h 2 1 0; have t3 := h 2 0 1; have t4 := h 0 2 1
  have t5 := h 0 1 2; have t6 := h 1 0 2
  calc _ ≤ |x 1 * y 2 * z 0| + |x 2 * y 1 * z 0| + |x 2 * y 0 * z 1| + |x 0 * y 2 * z 1| +
        |x 0 * y 1 * z 2| + |x 1 * y 0 * z 2| := by
          refine (abs_sub _ _).trans ?_; gcongr
          refine (abs_add_le _ _).trans ?_; gcongr
          refine (abs_sub _ _).trans ?_; gcongr
          refine (abs_add_le _ _).trans ?_; gcongr
          exact abs_sub _ _
    _ ≤ _ := by linarith

theorem abs_dot3_le {x y : Fin 3 → ℝ} {η : ℝ} (hx : ∀ α, |x α| ≤ η) (hy : ∀ α, |y α| ≤ η) :
    |dot3 x y| ≤ 3 * η ^ 2 := by
  unfold dot3
  have h0 := abs_mul_le_sq (hx 0) (hy 0); have h1 := abs_mul_le_sq (hx 1) (hy 1)
  have h2 := abs_mul_le_sq (hx 2) (hy 2)
  calc _ ≤ |x 0 * y 0| + |x 1 * y 1| + |x 2 * y 2| := by
        refine (abs_add_le _ _).trans ?_; gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

theorem abs_crossc_le {a b c e η : ℝ} (ha : |a| ≤ η) (hb : |b| ≤ η) (hc : |c| ≤ η) (he : |e| ≤ η) :
    |a * b - c * e| ≤ 2 * η ^ 2 := by
  have := abs_mul_le_sq ha hb; have := abs_mul_le_sq hc he
  have := abs_sub (a * b) (c * e); linarith

theorem abs_quart4_le {w1 w2 w3 w4 : Fin 3 → ℝ} {η : ℝ} (h1 : ∀ α, |w1 α| ≤ η)
    (h2 : ∀ α, |w2 α| ≤ η) (h3 : ∀ α, |w3 α| ≤ η) (h4 : ∀ α, |w4 α| ≤ η) :
    |quart4 w1 w2 w3 w4| ≤ 21 * η ^ 4 := by
  unfold quart4
  have hη : 0 ≤ η := (abs_nonneg _).trans (h1 0)
  have hd12 := abs_dot3_le h1 h2; have hd34 := abs_dot3_le h3 h4
  have hp : |dot3 w1 w2 * dot3 w3 w4| ≤ 9 * η ^ 4 := by
    rw [abs_mul]; nlinarith [abs_nonneg (dot3 w1 w2), abs_nonneg (dot3 w3 w4)]
  have hc : ∀ i j, |w1 i * w2 j - w1 j * w2 i| ≤ 2 * η ^ 2 := fun i j =>
    abs_crossc_le (h1 i) (h2 j) (h1 j) (h2 i)
  have hc' : ∀ i j, |w3 i * w4 j - w3 j * w4 i| ≤ 2 * η ^ 2 := fun i j =>
    abs_crossc_le (h3 i) (h4 j) (h3 j) (h4 i)
  have hcc : ∀ i j k l, |(w1 i * w2 j - w1 j * w2 i) * (w3 k * w4 l - w3 l * w4 k)| ≤ 4 * η ^ 4 :=
    fun i j k l => by
      rw [abs_mul]
      have := hc i j; have := hc' k l
      nlinarith [abs_nonneg (w1 i * w2 j - w1 j * w2 i), abs_nonneg (w3 k * w4 l - w3 l * w4 k)]
  have e1 := hcc 1 2 1 2; have e2 := hcc 2 0 2 0; have e3 := hcc 0 1 0 1
  calc _ ≤ |dot3 w1 w2 * dot3 w3 w4| +
        (|(w1 1 * w2 2 - w1 2 * w2 1) * (w3 1 * w4 2 - w3 2 * w4 1)| +
         |(w1 2 * w2 0 - w1 0 * w2 2) * (w3 2 * w4 0 - w3 0 * w4 2)| +
         |(w1 0 * w2 1 - w1 1 * w2 0) * (w3 0 * w4 1 - w3 1 * w4 0)|) := by
        refine (abs_sub _ _).trans ?_; gcongr
        refine (abs_add_le _ _).trans ?_; gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

theorem sumsq_le {v : Fin 3 → ℝ} {η : ℝ} (hv : ∀ α, |v α| ≤ η) : ∑ α, v α ^ 2 ≤ 3 * η ^ 2 := by
  rw [Fin.sum_univ_three]
  have := fun α => (sq_abs (v α)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) (hv α) 2
  linarith [this 0, this 1, this 2]

theorem gnorm_bounds (v : Fin 3 → ℝ) :
    1 ≤ gnorm v ∧ gnorm v ≤ 1 + (∑ α, v α ^ 2) / 2 ∧ gnorm v ^ 2 = 1 + ∑ α, v α ^ 2 := by
  have h0 : 0 ≤ ∑ α, v α ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨?_, ?_, Real.sq_sqrt (by positivity)⟩
  · have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + ∑ α, v α ^ 2 by linarith)
    rwa [Real.sqrt_one] at this
  · rw [gnorm, Real.sqrt_le_iff]; constructor
    · positivity
    · nlinarith

/-- Bounds on the product of four gnomonic normalisers. -/
theorem gnorm_prod_bounds {n1 n2 n3 n4 A1 A2 A3 A4 η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1 / 12)
    (h1 : 1 ≤ n1) (h2 : 1 ≤ n2) (h3 : 1 ≤ n3) (h4 : 1 ≤ n4)
    (u1 : n1 ≤ 1 + A1 / 2) (u2 : n2 ≤ 1 + A2 / 2) (u3 : n3 ≤ 1 + A3 / 2) (u4 : n4 ≤ 1 + A4 / 2)
    (s1 : n1 ^ 2 = 1 + A1) (s2 : n2 ^ 2 = 1 + A2) (s3 : n3 ^ 2 = 1 + A3) (s4 : n4 ^ 2 = 1 + A4)
    (a1 : 0 ≤ A1) (a2 : 0 ≤ A2) (a3 : 0 ≤ A3) (a4 : 0 ≤ A4)
    (b1 : A1 ≤ 3 * η ^ 2) (b2 : A2 ≤ 3 * η ^ 2) (b3 : A3 ≤ 3 * η ^ 2) (b4 : A4 ≤ 3 * η ^ 2) :
    1 ≤ n1 * n2 * n3 * n4 ∧
      |n1 * n2 * n3 * n4 - 1 - (A1 + A2 + A3 + A4) / 2| ≤ 18 * η ^ 4 ∧
      n1 * n2 * n3 * n4 - 1 ≤ 7 * η ^ 2 := by
  have hη2 : η ^ 2 ≤ 1 / 144 := by nlinarith only [hη, hη1]
  have hη4 : 0 ≤ η ^ 4 := by positivity
  set D := n1 * n2 * n3 * n4 with hD
  set A := A1 + A2 + A3 + A4 with hA
  have hD1 : 1 ≤ D := by
    have k1 := mul_le_mul h1 h2 zero_le_one (by linarith)
    have k2 := mul_le_mul k1 h3 zero_le_one (by nlinarith only [h1, h2])
    have k3 := mul_le_mul k2 h4 zero_le_one (by linarith only [k2])
    simpa [hD] using k3
  -- upper bound
  have hup : D - 1 - A / 2 ≤ 16 * η ^ 4 := by
    obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = 3 * η ^ 2 / 2 := ⟨_, rfl⟩
    have c1 : A1 / 2 ≤ m := by rw [hmdef]; linarith only [b1]
    have c2 : A2 / 2 ≤ m := by rw [hmdef]; linarith only [b2]
    have c3 : A3 / 2 ≤ m := by rw [hmdef]; linarith only [b3]
    have c4 : A4 / 2 ≤ m := by rw [hmdef]; linarith only [b4]
    have hm0 : 0 ≤ m := by rw [hmdef]; positivity
    have hm : m ≤ 1 / 96 := by rw [hmdef]; linarith only [hη2]
    have hD' : D ≤ (1 + A1 / 2) * (1 + A2 / 2) * (1 + A3 / 2) * (1 + A4 / 2) := by
      rw [hD]
      have g1 := mul_le_mul u1 u2 (by linarith) (by linarith)
      have g2 := mul_le_mul g1 u3 (by linarith) (by positivity)
      exact mul_le_mul g2 u4 (by linarith) (by positivity)
    have hpair : ∀ x y : ℝ, 0 ≤ x → x ≤ m → 0 ≤ y → y ≤ m → x * y ≤ m * m :=
      fun x y hx hxm hy hym => mul_le_mul hxm hym hy (hx.trans hxm)
    have z1 : 0 ≤ A1 / 2 := by positivity
    have z2 : 0 ≤ A2 / 2 := by positivity
    have z3 : 0 ≤ A3 / 2 := by positivity
    have z4 : 0 ≤ A4 / 2 := by positivity
    have p12 := hpair _ _ z1 c1 z2 c2
    have p13 := hpair _ _ z1 c1 z3 c3
    have p14 := hpair _ _ z1 c1 z4 c4
    have p23 := hpair _ _ z2 c2 z3 c3
    have p24 := hpair _ _ z2 c2 z4 c4
    have p34 := hpair _ _ z3 c3 z4 c4
    have t123 : A1 / 2 * (A2 / 2) * (A3 / 2) ≤ m * m * m :=
      mul_le_mul p12 c3 z3 (mul_nonneg hm0 hm0)
    have t124 : A1 / 2 * (A2 / 2) * (A4 / 2) ≤ m * m * m :=
      mul_le_mul p12 c4 z4 (mul_nonneg hm0 hm0)
    have t134 : A1 / 2 * (A3 / 2) * (A4 / 2) ≤ m * m * m :=
      mul_le_mul p13 c4 z4 (mul_nonneg hm0 hm0)
    have t234 : A2 / 2 * (A3 / 2) * (A4 / 2) ≤ m * m * m :=
      mul_le_mul p23 c4 z4 (mul_nonneg hm0 hm0)
    have q1234 : A1 / 2 * (A2 / 2) * (A3 / 2) * (A4 / 2) ≤ m * m * m * m :=
      mul_le_mul t123 c4 z4 (by positivity)
    have hexp : (1 + A1 / 2) * (1 + A2 / 2) * (1 + A3 / 2) * (1 + A4 / 2) - 1 - A / 2 =
        A1 / 2 * (A2 / 2) + A1 / 2 * (A3 / 2) + A1 / 2 * (A4 / 2) + A2 / 2 * (A3 / 2) +
        A2 / 2 * (A4 / 2) + A3 / 2 * (A4 / 2) + A1 / 2 * (A2 / 2) * (A3 / 2) +
        A1 / 2 * (A2 / 2) * (A4 / 2) + A1 / 2 * (A3 / 2) * (A4 / 2) + A2 / 2 * (A3 / 2) * (A4 / 2) +
        A1 / 2 * (A2 / 2) * (A3 / 2) * (A4 / 2) := by rw [hA]; ring
    have hmm0 : 0 ≤ m * m := mul_nonneg hm0 hm0
    have k1 : m * m * m ≤ m * m * (1 / 96) := mul_le_mul_of_nonneg_left hm hmm0
    have k2 : m * m * m * m ≤ m * m * m * (1 / 96) :=
      mul_le_mul_of_nonneg_left hm (mul_nonneg hmm0 hm0)
    have k3 : m * m = 9 / 4 * η ^ 4 := by rw [hmdef]; ring
    have k4 : 0 ≤ m * m * m := mul_nonneg hmm0 hm0
    linarith only [hD', hexp, p12, p13, p14, p23, p24, p34, t123, t124, t134, t234, q1234,
      k1, k2, k3, k4, hmm0]
  -- lower bound
  have hA0 : 0 ≤ A := by positivity
  have hA12 : A ≤ 12 * η ^ 2 := by linarith only [b1, b2, b3, b4, hA]
  have hAle : A ≤ 1 := by linarith only [hA12, hη2]
  have hlo : -(18 * η ^ 4) ≤ D - 1 - A / 2 := by
    have hDsq : 1 + A ≤ D ^ 2 := by
      have e : D ^ 2 = (1 + A1) * (1 + A2) * (1 + A3) * (1 + A4) := by
        rw [hD, mul_pow, mul_pow, mul_pow, s1, s2, s3, s4]
      rw [e, hA]
      have r2 : 1 + A1 + A2 ≤ (1 + A1) * (1 + A2) := by nlinarith only [mul_nonneg a1 a2]
      have r3 : 1 + A1 + A2 + A3 ≤ (1 + A1) * (1 + A2) * (1 + A3) := by
        have := mul_le_mul_of_nonneg_right r2 (show 0 ≤ 1 + A3 by linarith)
        nlinarith only [this, mul_nonneg (add_nonneg a1 a2) a3]
      have := mul_le_mul_of_nonneg_right r3 (show 0 ≤ 1 + A4 by linarith)
      nlinarith only [this, mul_nonneg (add_nonneg (add_nonneg a1 a2) a3) a4]
    have hAA : A ^ 2 ≤ A := by nlinarith only [hA0, hAle]
    have ht0 : 0 ≤ 1 + A / 2 - A ^ 2 / 8 := by linarith only [hAA, hA0]
    have ht : (1 + A / 2 - A ^ 2 / 8) ^ 2 ≤ D ^ 2 := by
      have e2 : (1 + A / 2 - A ^ 2 / 8) ^ 2 = 1 + A - A ^ 3 / 8 + A ^ 4 / 64 := by ring
      have h8 : A ^ 4 ≤ 8 * A ^ 3 := by
        have e4 : A ^ 4 = A ^ 3 * A := by ring
        rw [e4]; nlinarith only [pow_nonneg hA0 3, hAle]
      linarith only [e2, h8, hDsq, pow_nonneg hA0 3]
    have hle := (pow_le_pow_iff_left₀ ht0 (by linarith) (by norm_num : (2 : ℕ) ≠ 0)).mp ht
    have hAsq : A ^ 2 ≤ 144 * η ^ 4 := by
      have := pow_le_pow_left₀ hA0 hA12 2
      have e3 : (12 * η ^ 2) ^ 2 = 144 * η ^ 4 := by ring
      linarith only [this, e3]
    linarith only [hle, hAsq]
  refine ⟨hD1, abs_le.mpr ⟨hlo, by linarith only [hup, hη4]⟩, ?_⟩
  have : 16 * η ^ 4 ≤ η ^ 2 := by
    have e4 : η ^ 4 = η ^ 2 * η ^ 2 := by ring
    rw [e4]; nlinarith only [hη2, sq_nonneg η]
  linarith only [hup, hA12, this]

/-- **Third-order Taylor bound for one Wilson plaquette in gnomonic coordinates.**  If every
component of `a, b, c, e` is at most `η ≤ 1/12` in absolute value, then
`|1 − ½tr(Q(a)Q(b)Q(c)⁻¹Q(e)⁻¹) − ½|a + b − c − e|²| ≤ 42 η³`. -/
theorem plaq_taylor (a b c e : Fin 3 → ℝ) {η : ℝ} (hη1 : η ≤ 1 / 12)
    (ha : ∀ α, |a α| ≤ η) (hb : ∀ α, |b α| ≤ η) (hc : ∀ α, |c α| ≤ η) (he : ∀ α, |e α| ≤ η) :
    |(1 - SU2.halfTr (SU2.mul (SU2.mul (SU2.mul (chartQ a) (chartQ b)) (SU2.inv (chartQ c)))
        (SU2.inv (chartQ e)))) - (1 / 2) * ∑ α, (a α + b α - c α - e α) ^ 2| ≤ 42 * η ^ 3 := by
  have hη : 0 ≤ η := (abs_nonneg _).trans (ha 0)
  have hc' : ∀ α, |(-c) α| ≤ η := fun α => by simpa using hc α
  have he' : ∀ α, |(-e) α| ≤ η := fun α => by simpa using he α
  obtain ⟨na1, na2, na3⟩ := gnorm_bounds a
  obtain ⟨nb1, nb2, nb3⟩ := gnorm_bounds b
  obtain ⟨nc1, nc2, nc3⟩ := gnorm_bounds c
  obtain ⟨ne1, ne2, ne3⟩ := gnorm_bounds e
  obtain ⟨hD1, hDA, hD7⟩ := gnorm_prod_bounds hη hη1 na1 nb1 nc1 ne1 na2 nb2 nc2 ne2 na3 nb3 nc3 ne3
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (sumsq_le ha) (sumsq_le hb) (sumsq_le hc) (sumsq_le he)
  set D := gnorm a * gnorm b * gnorm c * gnorm e with hD
  set A := ∑ α, a α ^ 2 + ∑ α, b α ^ 2 + ∑ α, c α ^ 2 + ∑ α, e α ^ 2 with hA
  set P := re4 a b (-c) (-e) with hP
  set T3 := det3 a b (-c) + det3 a b (-e) + det3 a (-c) (-e) + det3 b (-c) (-e) with hT3def
  set T4 := quart4 a b (-c) (-e) with hT4def
  have hT3 : |T3| ≤ 24 * η ^ 3 := by
    have k1 := abs_det3_le ha hb hc'; have k2 := abs_det3_le ha hb he'
    have k3 := abs_det3_le ha hc' he'; have k4 := abs_det3_le hb hc' he'
    have k5 := abs_add_le (det3 a b (-c) + det3 a b (-e) + det3 a (-c) (-e)) (det3 b (-c) (-e))
    have k6 := abs_add_le (det3 a b (-c) + det3 a b (-e)) (det3 a (-c) (-e))
    have k7 := abs_add_le (det3 a b (-c)) (det3 a b (-e))
    rw [hT3def]; linarith only [k1, k2, k3, k4, k5, k6, k7]
  have hT4 : |T4| ≤ 21 * η ^ 4 := abs_quart4_le ha hb hc' he'
  set Q := (1 / 2) * ∑ α, (a α + b α - c α - e α) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hQ24 : Q ≤ 24 * η ^ 2 := by
    have hs : ∀ α, (a α + b α - c α - e α) ^ 2 ≤ (4 * η) ^ 2 := fun α => by
      have k1 := abs_sub (a α + b α - c α) (e α); have k2 := abs_sub (a α + b α) (c α)
      have k3 := abs_add_le (a α) (b α)
      have k : |a α + b α - c α - e α| ≤ 4 * η := by
        linarith only [k1, k2, k3, ha α, hb α, hc α, he α]
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) k 2
    rw [hQ, Fin.sum_univ_three]
    linarith only [hs 0, hs 1, hs 2]
  have hQdots : Q = A / 2 + (dot3 a b + dot3 a (-c) + dot3 a (-e) + dot3 b (-c) + dot3 b (-e) +
      dot3 (-c) (-e)) := by
    rw [hQ, hA]; simp only [Fin.sum_univ_three, dot3, Pi.neg_apply]; ring
  have hkey : D - P - Q * D = (D - 1 - A / 2) - Q * (D - 1) - T3 - T4 := by
    rw [hP, re4, hQdots, hT3def, hT4def]; ring
  have hQD : |Q * (D - 1)| ≤ 168 * η ^ 4 := by
    rw [abs_of_nonneg (mul_nonneg hQ0 (by linarith))]
    have := mul_le_mul hQ24 hD7 (by linarith) (by positivity)
    have e : 24 * η ^ 2 * (7 * η ^ 2) = 168 * η ^ 4 := by ring
    linarith only [this, e]
  have h4 : η ^ 4 ≤ η ^ 3 / 12 := by
    have e : η ^ 4 = η ^ 3 * η := by ring
    rw [e]; nlinarith only [pow_nonneg hη 3, hη1]
  have hnum : |D - P - Q * D| ≤ 42 * η ^ 3 := by
    rw [hkey]
    have k1 := abs_sub (D - 1 - A / 2 - Q * (D - 1) - T3) T4
    have k2 := abs_sub (D - 1 - A / 2 - Q * (D - 1)) T3
    have k3 := abs_sub (D - 1 - A / 2) (Q * (D - 1))
    linarith only [k1, k2, k3, hDA, hQD, hT3, hT4, h4, pow_nonneg hη 3]
  have ha0 : SU2.halfTr (SU2.mul (SU2.mul (SU2.mul (chartQ a) (chartQ b)) (SU2.inv (chartQ c)))
      (SU2.inv (chartQ e))) = P / D := by
    rw [hP, ← plaq_chart_a0 a b c e, SU2.halfTr, hD, mul_div_assoc, div_self (by positivity),
      mul_one]
  rw [ha0]
  have e : 1 - P / D - Q = (D - P - Q * D) / D := by field_simp
  rw [e, abs_div, abs_of_pos (by linarith : (0 : ℝ) < D), div_le_iff₀ (by linarith)]
  have := mul_le_mul_of_nonneg_left hD1 (by positivity : (0 : ℝ) ≤ 42 * η ^ 3)
  linarith only [hnum, this]


private def coordAxis (i : Fin 3) : Fin 3 → ℝ := fun j => if j = i then 1 else 0

/-- The signed half trace in the native gnomonic chart. -/
noncomputable def plaqChartHalfTr (a b c e : Fin 3 → ℝ) : ℝ :=
  SU2.halfTr (SU2.mul (SU2.mul (SU2.mul (chartQ a) (chartQ b))
    (SU2.inv (chartQ c))) (SU2.inv (chartQ e)))

/-- The numerator's coefficient in the first factor's chosen chart coordinate. -/
def plaqChartLeadingCoeff (b c e : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  -(b i - c i - e i) + det3 (coordAxis i) b (-c) +
    det3 (coordAxis i) b (-e) + det3 (coordAxis i) (-c) (-e) +
    quart4 (coordAxis i) b (-c) (-e)

private theorem re4_update_first (a b c e : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) :
    re4 (Function.update a i t) b (-c) (-e) =
      re4 (Function.update a i 0) b (-c) (-e) + t * plaqChartLeadingCoeff b c e i := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  rcases hi with rfl | rfl | rfl <;>
    simp [re4, plaqChartLeadingCoeff, dot3, det3, quart4, coordAxis, Function.update,
      h01, h02, h12, Ne.symm h01, Ne.symm h02, Ne.symm h12] <;> ring

private theorem gnorm_update_first (a : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) :
    gnorm (Function.update a i t) = Real.sqrt ((1 + ∑ j, (Function.update a i 0 j) ^ 2) + t ^ 2) := by
  unfold gnorm
  congr 1
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  rcases hi with rfl | rfl | rfl <;>
    simp [Fin.sum_univ_three, Function.update, h01, h02, h12, Ne.symm h01, Ne.symm h02,
      Ne.symm h12] <;> ring

/-- Exact derivative of the first-factor chart half trace. The second
term differentiates the positive gnomonic normalizer. -/
theorem hasDerivAt_plaqChartHalfTr_update_first (a b c e : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun t => plaqChartHalfTr (Function.update a i t) b c e)
      (plaqChartLeadingCoeff b c e i / (gnorm a * gnorm b * gnorm c * gnorm e) -
        plaqChartHalfTr a b c e * a i / gnorm a ^ 2) (a i) := by
  let q := plaqChartLeadingCoeff b c e i
  let P := re4 (Function.update a i 0) b (-c) (-e)
  let M := 1 + ∑ j, (Function.update a i 0 j) ^ 2
  let D₀ := gnorm b * gnorm c * gnorm e
  have hM : 0 < M := by dsimp only [M]; positivity
  have hD₀ : 0 < D₀ := mul_pos (mul_pos (gnorm_pos _) (gnorm_pos _)) (gnorm_pos _)
  have hG : Real.sqrt (M + (a i) ^ 2) = gnorm a := by
    rw [← gnorm_update_first a i (a i), Function.update_eq_self]
  have hNum := (hasDerivAt_const (a i) P).add ((hasDerivAt_id (a i)).mul_const q)
  have hSq := (hasDerivAt_const (a i) M).add ((hasDerivAt_id (a i)).pow 2)
  have hPos : 0 < M + (a i) ^ 2 := add_pos_of_pos_of_nonneg hM (sq_nonneg _)
  have hDen := (hSq.sqrt hPos.ne').mul_const D₀
  have hd : Real.sqrt (M + (a i) ^ 2) * D₀ ≠ 0 :=
    (mul_pos (Real.sqrt_pos.mpr hPos) hD₀).ne'
  have h := hNum.div hDen hd
  have hRep (t : ℝ) : plaqChartHalfTr (Function.update a i t) b c e =
      (P + t * q) / (Real.sqrt (M + t ^ 2) * D₀) := by
    have h₀ := plaq_chart_a0 (Function.update a i t) b c e
    change plaqChartHalfTr (Function.update a i t) b c e *
      (gnorm (Function.update a i t) * gnorm b * gnorm c * gnorm e) = _ at h₀
    rw [re4_update_first, gnorm_update_first] at h₀
    apply (eq_div_iff (mul_pos (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hM (sq_nonneg t))) hD₀).ne').2
    simpa only [P, q, M, D₀, mul_assoc] using h₀
  have hValue := hRep (a i)
  rw [Function.update_eq_self, hG] at hValue
  simp only [Pi.add_apply, Pi.pow_apply, id_eq, zero_add, Nat.cast_ofNat, hG] at h
  have hfun : (fun t => (P + t * q) / (Real.sqrt (M + t ^ 2) * D₀)) =
      fun t => plaqChartHalfTr (Function.update a i t) b c e := funext fun t => (hRep t).symm
  rw [← hfun, hValue]
  convert h using 1 <;> try rfl
  have h₀ : gnorm a ≠ 0 := (gnorm_pos _).ne'
  have hb := (gnorm_pos b).ne'
  have hc := (gnorm_pos c).ne'
  have he := (gnorm_pos e).ne'
  dsimp only [D₀, q] at *
  field_simp
  ring

private theorem abs_det3_coordAxis_le {u v : Fin 3 → ℝ} {η : ℝ}
    (hu : ∀ j, |u j| ≤ η) (hv : ∀ j, |v j| ≤ η) (i : Fin 3) :
    |det3 (coordAxis i) u v| ≤ 2 * η ^ 2 := by
  fin_cases i
  · simpa [det3, coordAxis, sub_eq_add_neg, add_comm] using abs_crossc_le (hu 1) (hv 2) (hu 2) (hv 1)
  · simpa [det3, coordAxis, sub_eq_add_neg, add_comm] using abs_crossc_le (hu 2) (hv 0) (hu 0) (hv 2)
  · simpa [det3, coordAxis, sub_eq_add_neg, add_comm] using abs_crossc_le (hu 0) (hv 1) (hu 1) (hv 0)

private theorem abs_quart4_coordAxis_le {b c e : Fin 3 → ℝ} {η : ℝ}
    (hb : ∀ j, |b j| ≤ η) (hc : ∀ j, |c j| ≤ η) (he : ∀ j, |e j| ≤ η) (i : Fin 3) :
    |quart4 (coordAxis i) b c e| ≤ 9 * η ^ 3 := by
  have hη : 0 ≤ η := (abs_nonneg _).trans (hb 0)
  have hd : dot3 (coordAxis i) b = b i := by fin_cases i <;> simp [dot3, coordAxis]
  have hP : |dot3 (coordAxis i) b * dot3 c e| ≤ 3 * η ^ 3 := by
    rw [abs_mul, hd]
    have h := mul_le_mul (hb i) (abs_dot3_le hc he) (abs_nonneg _) hη
    nlinarith only [h]
  have hAxis (j k : Fin 3) (hjk : j ≠ k) :
      |coordAxis i j * b k - coordAxis i k * b j| ≤ η := by
    by_cases hj : j = i
    · have hk : k ≠ i := fun h => hjk (hj.trans h.symm)
      simpa [coordAxis, hj, hk] using hb k
    · by_cases hk : k = i
      · simpa [coordAxis, hj, hk] using hb j
      · simp [coordAxis, hj, hk, hη]
  have hCross (j k : Fin 3) (hjk : j ≠ k) :
      |(coordAxis i j * b k - coordAxis i k * b j) * (c j * e k - c k * e j)| ≤ 2 * η ^ 3 := by
    rw [abs_mul]
    have h := mul_le_mul (hAxis j k hjk) (abs_crossc_le (hc j) (he k) (hc k) (he j))
      (abs_nonneg _) hη
    nlinarith only [h]
  have h1 := hCross 1 2 (by decide)
  have h2 := hCross 2 0 (by decide)
  have h3 := hCross 0 1 (by decide)
  unfold quart4
  refine (abs_sub _ _).trans ?_
  linarith only [hP, h1, h2, h3, abs_add_le
      ((coordAxis i 1 * b 2 - coordAxis i 2 * b 1) * (c 1 * e 2 - c 2 * e 1))
      ((coordAxis i 2 * b 0 - coordAxis i 0 * b 2) * (c 2 * e 0 - c 0 * e 2)),
    abs_add_le (((coordAxis i 1 * b 2 - coordAxis i 2 * b 1) * (c 1 * e 2 - c 2 * e 1)) +
        ((coordAxis i 2 * b 0 - coordAxis i 0 * b 2) * (c 2 * e 0 - c 0 * e 2)))
      ((coordAxis i 0 * b 1 - coordAxis i 1 * b 0) * (c 0 * e 1 - c 1 * e 0))]

/-- The gnomonic numerator's first-coordinate derivative differs
from its axial linear coefficient by a quadratic error. -/
theorem abs_plaqChartLeadingCoeff_add_linear_le
    {b c e : Fin 3 → ℝ} {η : ℝ} (hη : η ≤ 1 / 12)
    (hb : ∀ j, |b j| ≤ η) (hc : ∀ j, |c j| ≤ η) (he : ∀ j, |e j| ≤ η) (i : Fin 3) :
    |plaqChartLeadingCoeff b c e i + (b i - c i - e i)| ≤ 7 * η ^ 2 := by
  have hc' (j : Fin 3) : |(-c) j| ≤ η := by simpa only [Pi.neg_apply, abs_neg] using hc j
  have he' (j : Fin 3) : |(-e) j| ≤ η := by simpa only [Pi.neg_apply, abs_neg] using he j
  have heq : plaqChartLeadingCoeff b c e i + (b i - c i - e i) =
      det3 (coordAxis i) b (-c) + det3 (coordAxis i) b (-e) +
      det3 (coordAxis i) (-c) (-e) + quart4 (coordAxis i) b (-c) (-e) := by
    unfold plaqChartLeadingCoeff
    ring
  rw [heq]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add_left ((abs_add_le
    (det3 (coordAxis i) b (-c) + det3 (coordAxis i) b (-e))
    (det3 (coordAxis i) (-c) (-e))).trans
    (add_le_add_left (abs_add_le (det3 (coordAxis i) b (-c)) (det3 (coordAxis i) b (-e))) _)) _).trans ?_
  have h1 := abs_det3_coordAxis_le hb hc' i
  have h2 := abs_det3_coordAxis_le hb he' i
  have h3 := abs_det3_coordAxis_le hc' he' i
  have h4 := abs_quart4_coordAxis_le hb hc' he' i
  have hη3 := mul_le_mul_of_nonneg_right hη (sq_nonneg η)
  nlinarith only [h1, h2, h3, h4, hη3, sq_nonneg η]

/-- Uniform small-chart error in the first-coordinate physical plaquette score. -/
theorem abs_deriv_plaqChartHalfTr_add_axial_le {a b c e : Fin 3 → ℝ} {η : ℝ}
    (hη : η ≤ 1 / 12) (ha : ∀ j, |a j| ≤ η) (hb : ∀ j, |b j| ≤ η)
    (hc : ∀ j, |c j| ≤ η) (he : ∀ j, |e j| ≤ η) (i : Fin 3) :
    |deriv (fun t => plaqChartHalfTr (Function.update a i t) b c e) (a i) +
      (a i + b i - c i - e i)| ≤ 12 * η ^ 2 := by
  let D := gnorm a * gnorm b * gnorm c * gnorm e
  let L := b i - c i - e i
  let n := gnorm a
  let H := plaqChartHalfTr a b c e
  let q := plaqChartLeadingCoeff b c e i
  have hη₀ := (abs_nonneg _).trans (ha 0)
  obtain ⟨a₁, a₂, a₃⟩ := gnorm_bounds a
  obtain ⟨b₁, b₂, b₃⟩ := gnorm_bounds b
  obtain ⟨c₁, c₂, c₃⟩ := gnorm_bounds c
  obtain ⟨e₁, e₂, e₃⟩ := gnorm_bounds e
  have hN (v : Fin 3 → ℝ) : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨hD, _, hDE⟩ :=
    gnorm_prod_bounds hη₀ hη a₁ b₁ c₁ e₁ a₂ b₂ c₂ e₂ a₃ b₃ c₃ e₃ (hN a) (hN b) (hN c) (hN e)
      (sumsq_le ha) (sumsq_le hb) (sumsq_le hc) (sumsq_le he)
  have hn : 1 ≤ n ^ 2 := by change 1 ≤ gnorm a ^ 2; rw [a₃]; linarith only [hN a]
  have hnE : |n ^ 2 - 1| ≤ 3 * η ^ 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hn)]
    change gnorm a ^ 2 - 1 ≤ _
    rw [a₃]
    linarith only [sumsq_le ha]
  have hD₀ : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hn₀ : 0 < n ^ 2 := lt_of_lt_of_le zero_lt_one hn
  have hL : |L| ≤ 3 * η := by
    dsimp only [L]
    linarith only [abs_sub (b i - c i) (e i), abs_sub (b i) (c i), hb i, hc i, he i]
  have hQ : (1 / 2 : ℝ) * ∑ j, (a j + b j - c j - e j) ^ 2 ≤ 24 * η ^ 2 := by
    have h j : (a j + b j - c j - e j) ^ 2 ≤ 16 * η ^ 2 := by
      have hB : |a j + b j - c j - e j| ≤ 4 * η := by
        linarith only [abs_sub (a j + b j - c j) (e j), abs_sub (a j + b j) (c j),
          abs_add_le (a j) (b j), ha j, hb j, hc j, he j]
      rw [← sq_abs]
      nlinarith only [pow_le_pow_left₀ (abs_nonneg _) hB 2]
    rw [Fin.sum_univ_three]
    linarith only [h 0, h 1, h 2]
  have hη₃ := mul_le_mul_of_nonneg_right hη (sq_nonneg η)
  have hH : |1 - H| ≤ 28 * η ^ 2 := by
    let Q := (1 / 2 : ℝ) * ∑ j, (a j + b j - c j - e j) ^ 2
    have hQ₀ : 0 ≤ Q := by dsimp only [Q]; positivity
    have hQbound : Q ≤ 24 * η ^ 2 := hQ
    have hTaylor : |1 - H - Q| ≤ 42 * η ^ 3 := plaq_taylor a b c e hη ha hb hc he
    calc
      _ = |(1 - H - Q) + Q| := by ring_nf
      _ ≤ |1 - H - Q| + |Q| := abs_add_le _ _
      _ ≤ _ := by rw [abs_of_nonneg hQ₀]; nlinarith only [hTaylor, hQbound, hη₃, sq_nonneg η]
  have hq : |q + L| ≤ 7 * η ^ 2 := abs_plaqChartLeadingCoeff_add_linear_le hη hb hc he i
  have hPart₁ : |(q + L) / D| ≤ 7 * η ^ 2 := by
    rw [abs_div, abs_of_pos hD₀]
    exact (div_le_self (abs_nonneg _) hD).trans hq
  have hPart₂ : |L * (D - 1) / D| ≤ 21 * η ^ 3 := by
    rw [abs_div, abs_of_pos hD₀, abs_mul, abs_of_nonneg (sub_nonneg.mpr hD)]
    apply (div_le_self (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hD)) hD).trans
    have h := mul_le_mul hL hDE (sub_nonneg.mpr hD) (by positivity : 0 ≤ 3 * η)
    nlinarith only [h]
  have hPart₃ : |a i * ((n ^ 2 - 1) + (1 - H)) / n ^ 2| ≤ 31 * η ^ 3 := by
    rw [abs_div, abs_of_pos hn₀, abs_mul]
    apply (div_le_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hn).trans
    have hA : |(n ^ 2 - 1) + (1 - H)| ≤ 31 * η ^ 2 := by
      linarith only [abs_add_le (n ^ 2 - 1) (1 - H), hnE, hH]
    have h := mul_le_mul (ha i) hA (abs_nonneg _) hη₀
    nlinarith only [h]
  rw [(hasDerivAt_plaqChartHalfTr_update_first a b c e i).deriv]
  change |q / D - H * a i / n ^ 2 + (a i + b i - c i - e i)| ≤ _
  have hEq : q / D - H * a i / n ^ 2 + (a i + b i - c i - e i) =
      (q + L) / D + L * (D - 1) / D + a i * ((n ^ 2 - 1) + (1 - H)) / n ^ 2 := by
    dsimp only [L]
    have hnPos : 0 < n := gnorm_pos a
    field_simp [hD₀.ne', hnPos.ne']
    ring
  rw [hEq]
  have h₁ := abs_add_le ((q + L) / D) (L * (D - 1) / D)
  have h₂ := abs_add_le ((q + L) / D + L * (D - 1) / D) (a i * ((n ^ 2 - 1) + (1 - H)) / n ^ 2)
  nlinarith only [h₁, h₂, hPart₁, hPart₂, hPart₃, hη₃, sq_nonneg η]

/-- The plaquette half trace as an ordered product of already signed chart vectors. -/
noncomputable def plaqChartSignedHalfTr (w : Fin 4 → Fin 3 → ℝ) : ℝ :=
  SU2.halfTr (SU2.mul (SU2.mul (SU2.mul (chartQ (w 0)) (chartQ (w 1)))
    (chartQ (w 2))) (chartQ (w 3)))

private theorem chartQ_neg_eq_inv (v : Fin 3 → ℝ) : chartQ (-v) = SU2.inv (chartQ v) := by
  ext <;> simp [chartQ, SU2.inv, Pi.neg_apply, neg_div]

private theorem plaqChartSignedHalfTr_eq (w : Fin 4 → Fin 3 → ℝ) :
    plaqChartSignedHalfTr w = plaqChartHalfTr (w 0) (w 1) (-w 2) (-w 3) := by
  simp only [plaqChartSignedHalfTr, plaqChartHalfTr, chartQ_neg_eq_inv, SU2.inv_inv]

private theorem halfTr_mul_four_rotate (a b c e : SU2) :
    SU2.halfTr (SU2.mul (SU2.mul (SU2.mul a b) c) e) =
      SU2.halfTr (SU2.mul (SU2.mul (SU2.mul b c) e) a) := by
  calc
    _ = SU2.halfTr (SU2.mul a (SU2.mul (SU2.mul b c) e)) := by simp only [SU2.mul_assoc]
    _ = _ := SU2.halfTr_mul_comm _ _

private theorem plaqChartSignedHalfTr_rotate (w : Fin 4 → Fin 3 → ℝ) (k : Fin 4) :
    plaqChartSignedHalfTr (fun j => w (j + k)) = plaqChartSignedHalfTr w := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  let a := chartQ (w 0)
  let b := chartQ (w 1)
  let c := chartQ (w 2)
  let e := chartQ (w 3)
  rcases hk with rfl | rfl | rfl | rfl
  · rfl
  · change SU2.halfTr (SU2.mul (SU2.mul (SU2.mul b c) e) a) = _
    exact (halfTr_mul_four_rotate a b c e).symm
  · change SU2.halfTr (SU2.mul (SU2.mul (SU2.mul c e) a) b) = _
    exact ((halfTr_mul_four_rotate a b c e).trans (halfTr_mul_four_rotate b c e a)).symm
  · change SU2.halfTr (SU2.mul (SU2.mul (SU2.mul e a) b) c) = _
    exact (halfTr_mul_four_rotate e a b c)

private theorem plaqChartSignedHalfTr_update_slot_eq (w : Fin 4 → Fin 3 → ℝ)
    (k : Fin 4) (u : Fin 3 → ℝ) :
    plaqChartSignedHalfTr (Function.update w k u) =
      plaqChartHalfTr u (w (1 + k)) (-(w (2 + k))) (-(w (3 + k))) := by
  rw [← plaqChartSignedHalfTr_rotate (Function.update w k u) k, plaqChartSignedHalfTr_eq]
  have h (j : Fin 4) (hj : j ≠ 0) : j + k ≠ k := by
    intro h
    apply hj
    exact add_right_cancel (h.trans (zero_add k).symm)
  simp only [zero_add, Function.update_self, Function.update_of_ne (h 1 (by decide)),
    Function.update_of_ne (h 2 (by decide)), Function.update_of_ne (h 3 (by decide))]

theorem differentiableAt_plaqChartSignedHalfTr_update_slot
    (w : Fin 4 → Fin 3 → ℝ) (k : Fin 4) (i : Fin 3) :
    DifferentiableAt ℝ
      (fun t => plaqChartSignedHalfTr (Function.update w k (Function.update (w k) i t))) (w k i) := by
  have hfun : (fun t => plaqChartSignedHalfTr (Function.update w k (Function.update (w k) i t))) =
      fun t => plaqChartHalfTr (Function.update (w k) i t) (w (1 + k)) (-(w (2 + k))) (-(w (3 + k))) :=
    funext fun _ => plaqChartSignedHalfTr_update_slot_eq w k _
  rw [hfun]
  exact (hasDerivAt_plaqChartHalfTr_update_first _ _ _ _ i).differentiableAt

/-- In any signed slot, the physical plaquette chart score agrees with the
axial score up to a quadratic error in the maximum chart radius. -/
theorem abs_deriv_plaqChartSignedHalfTr_add_axial_le (w : Fin 4 → Fin 3 → ℝ) {η : ℝ}
    (hη : η ≤ 1 / 12) (hw : ∀ k i, |w k i| ≤ η) (k : Fin 4) (i : Fin 3) :
    |deriv (fun t => plaqChartSignedHalfTr (Function.update w k (Function.update (w k) i t)))
      (w k i) + ∑ j : Fin 4, w j i| ≤ 12 * η ^ 2 := by
  have hfun : (fun t => plaqChartSignedHalfTr (Function.update w k (Function.update (w k) i t))) =
      fun t => plaqChartHalfTr (Function.update (w k) i t) (w (1 + k)) (-(w (2 + k))) (-(w (3 + k))) :=
    funext fun t => plaqChartSignedHalfTr_update_slot_eq w k _
  rw [hfun]
  have hsum : (∑ j : Fin 4, w j i) = w k i + w (1 + k) i + w (2 + k) i + w (3 + k) i := by
    rw [Fin.sum_univ_four]
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk with rfl | rfl | rfl | rfl
    · rfl
    · change w 0 i + w 1 i + w 2 i + w 3 i = w 1 i + w 2 i + w 3 i + w 0 i
      ring
    · change w 0 i + w 1 i + w 2 i + w 3 i = w 2 i + w 3 i + w 0 i + w 1 i
      ring
    · change w 0 i + w 1 i + w 2 i + w 3 i = w 3 i + w 0 i + w 1 i + w 2 i
      ring
  rw [hsum]
  simpa only [Pi.neg_apply, sub_neg_eq_add] using
    abs_deriv_plaqChartHalfTr_add_axial_le (c := -(w (2 + k))) (e := -(w (3 + k)))
      hη (hw k) (hw (1 + k))
      (fun j => by simpa only [Pi.neg_apply, abs_neg] using hw (2 + k) j)
      (fun j => by simpa only [Pi.neg_apply, abs_neg] using hw (3 + k) j) i

/-- The fine configuration at the trivial background with block-unit fluctuation `Ã`:
`W_ℓ = Q((s/√β) Ã_ℓ)` (Stage 3's `Ufine oneCfg (1/√β) (s Ã)`, inverse of `fluctCoord`). -/
noncomputable def fineCfg (β : ℝ) (At : AdjForm d s N → ℝ) : Link d s N → SU2 :=
  Ufine oneCfg (1 / Real.sqrt β) fun q => (s : ℝ) * At q

omit [NeZero s] [NeZero N] in
theorem fineCfg_apply (β : ℝ) (At : AdjForm d s N → ℝ) (ℓ : Link d s N) :
    fineCfg β At ℓ = chartQ fun α => 1 / Real.sqrt β * ((s : ℝ) * At (ℓ, α)) := by
  simp only [fineCfg, Ufine, oneCfg]; rw [← BalabanStage4Regularity.one_def, SU2.mul_one]

/-- **STEP 3 (Wilson part of `quad_approx`, kernel-checked).**  On the small-field box
`|Ã_q| ≤ p` with `144 s²p² ≤ β`:
`|β · wilsonDev(W(Ã)) − (s²/2) ∑_P (dÃ)_P²| ≤ 42 |Λ| d² s³p³ / √β`. -/
theorem wilson_quad_approx {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p)
    (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β)
    (At : AdjForm d s N → ℝ) (hA : ∀ q, |At q| ≤ p) :
    |β * wilsonDev (fineCfg (d := d) (s := s) (N := N) β At) -
        (s : ℝ) ^ 2 / 2 * ∑ P, ((curlMat (d := d) (s := s) (N := N)) *ᵥ At) P ^ 2| ≤
      42 * ((Fintype.card (Site d s N) : ℝ) * d * d) * ((s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β) := by
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hs0 : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  set η := (s : ℝ) * p / Real.sqrt β with hηdef
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 / 12 := by
    have hsq : η ^ 2 ≤ (1 / 12) ^ 2 := by
      rw [hηdef, div_pow, Real.sq_sqrt hβ.le, div_le_iff₀ hβ]; nlinarith
    exact (pow_le_pow_iff_left₀ hη0 (by norm_num) (by norm_num : (2 : ℕ) ≠ 0)).mp hsq
  have hcomp : ∀ q, |1 / Real.sqrt β * ((s : ℝ) * At q)| ≤ η := fun q => by
    rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hsβ), abs_of_pos hs0, hηdef]
    rw [div_eq_mul_one_div ((s : ℝ) * p), mul_comm ((s : ℝ) * p)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hA q) hs0.le) (by positivity)
  -- termwise bound
  set E := (s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β with hE
  have hterm : ∀ (x : Site d s N) (μ ν : Fin d),
      |β * (if μ < ν then 1 - SU2.halfTr (plaqT (fineCfg β At) x μ ν) else 0) -
        (s : ℝ) ^ 2 / 2 * ∑ α : Fin 3, ((curlMat (d := d) (s := s) (N := N)) *ᵥ At) ((x, μ, ν), α) ^ 2|
        ≤ 42 * E := by
    intro x μ ν
    by_cases h : μ < ν
    · simp only [curlMat_mulVec, if_pos h]
      have ht := plaq_taylor (fun α => 1 / Real.sqrt β * ((s : ℝ) * At ((x, μ), α)))
        (fun α => 1 / Real.sqrt β * ((s : ℝ) * At ((x + unitVec μ, ν), α)))
        (fun α => 1 / Real.sqrt β * ((s : ℝ) * At ((x + unitVec ν, μ), α)))
        (fun α => 1 / Real.sqrt β * ((s : ℝ) * At ((x, ν), α))) hη1
        (fun α => hcomp _) (fun α => hcomp _) (fun α => hcomp _) (fun α => hcomp _)
      have hpl : plaqT (fineCfg β At) x μ ν =
          SU2.mul (SU2.mul (SU2.mul (chartQ fun α => 1 / Real.sqrt β * ((s : ℝ) * At ((x, μ), α)))
            (chartQ fun α => 1 / Real.sqrt β * ((s : ℝ) * At ((x + unitVec μ, ν), α))))
            (SU2.inv (chartQ fun α => 1 / Real.sqrt β * ((s : ℝ) * At ((x + unitVec ν, μ), α)))))
            (SU2.inv (chartQ fun α => 1 / Real.sqrt β * ((s : ℝ) * At ((x, ν), α)))) := by
        simp only [plaqT, fineCfg_apply]
      rw [hpl]
      have hsum : (1 / 2) * ∑ α : Fin 3, (1 / Real.sqrt β * ((s : ℝ) * At ((x, μ), α)) +
          1 / Real.sqrt β * ((s : ℝ) * At ((x + unitVec μ, ν), α)) -
          1 / Real.sqrt β * ((s : ℝ) * At ((x + unitVec ν, μ), α)) -
          1 / Real.sqrt β * ((s : ℝ) * At ((x, ν), α))) ^ 2 =
          (1 / β) * ((s : ℝ) ^ 2 / 2 * ∑ α : Fin 3, (At ((x, μ), α) + At ((x + unitVec μ, ν), α) -
            At ((x + unitVec ν, μ), α) - At ((x, ν), α)) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        have : (1 / Real.sqrt β) ^ 2 = 1 / β := by rw [div_pow, Real.sq_sqrt hβ.le, one_pow]
        rw [← this]; ring
      rw [hsum] at ht
      set X := 1 - SU2.halfTr (SU2.mul (SU2.mul (SU2.mul
        (chartQ fun α => 1 / Real.sqrt β * ((s : ℝ) * At ((x, μ), α)))
        (chartQ fun α => 1 / Real.sqrt β * ((s : ℝ) * At ((x + unitVec μ, ν), α))))
        (SU2.inv (chartQ fun α => 1 / Real.sqrt β * ((s : ℝ) * At ((x + unitVec ν, μ), α)))))
        (SU2.inv (chartQ fun α => 1 / Real.sqrt β * ((s : ℝ) * At ((x, ν), α)))))
      set Y := (s : ℝ) ^ 2 / 2 * ∑ α : Fin 3, (At ((x, μ), α) + At ((x + unitVec μ, ν), α) -
            At ((x + unitVec ν, μ), α) - At ((x, ν), α)) ^ 2
      have e1 : β * X - Y = β * (X - 1 / β * Y) := by field_simp
      rw [e1, abs_mul, abs_of_pos hβ]
      have e2 : β * (42 * η ^ 3) = 42 * E := by
        rw [hηdef, hE, div_pow, mul_pow]
        have : Real.sqrt β ^ 3 = β * Real.sqrt β := by
          rw [pow_succ, Real.sq_sqrt hβ.le]
        rw [this]; field_simp
      rw [← e2]
      exact mul_le_mul_of_nonneg_left ht hβ.le
    · simp only [curlMat_mulVec, if_neg h]
      have : (0 : ℝ) ≤ E := by positivity
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
        mul_zero, sub_zero, abs_zero]
      linarith
  -- sum up
  have hsplit : ∑ P, ((curlMat (d := d) (s := s) (N := N)) *ᵥ At) P ^ 2 =
      ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d,
        ∑ α : Fin 3, ((curlMat (d := d) (s := s) (N := N)) *ᵥ At) ((x, μ, ν), α) ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
  rw [hsplit, wilsonDev, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ x : Site d s N, |β * ∑ μ : Fin d, ∑ ν : Fin d,
          (if μ < ν then 1 - SU2.halfTr (plaqT (fineCfg β At) x μ ν) else 0) -
        (s : ℝ) ^ 2 / 2 * ∑ μ : Fin d, ∑ ν : Fin d,
          ∑ α : Fin 3, ((curlMat (d := d) (s := s) (N := N)) *ᵥ At) ((x, μ, ν), α) ^ 2|
      ≤ ∑ _x : Site d s N, ∑ _μ : Fin d, ∑ _ν : Fin d, 42 * E := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ => hterm x μ ν)
    _ = _ := by simp [Finset.sum_const, Finset.card_univ]; ring

/-- **STEP 3 on the free coordinates**: for `y` with `|y_i| ≤ p` (pinned coordinates `0`),
`|β · wilsonDev(W(ext0 y)) − ½⟨y, K y⟩| ≤ 42 |Λ| d² s³p³/√β`. -/
theorem wilson_quad_approx_free {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p)
    (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β) (y : FreeIdx d s N → ℝ) (hy : ∀ i, |y i| ≤ p) :
    |β * wilsonDev (fineCfg (d := d) (s := s) (N := N) β (ext0 y)) -
        (1 / 2) * (y ⬝ᵥ ((axialK (d := d) (s := s) (N := N)) *ᵥ y))| ≤
      42 * ((Fintype.card (Site d s N) : ℝ) * d * d) * ((s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β) := by
  have hA : ∀ q, |ext0 y q| ≤ p := fun q => by
    unfold ext0; split_ifs
    · exact hy _
    · simpa using hp
  rw [axialK_quad, show (1 / 2 : ℝ) * ((s : ℝ) ^ 2 * ∑ P, ((curlMat (d := d) (s := s) (N := N)) *ᵥ
    ext0 y) P ^ 2) = (s : ℝ) ^ 2 / 2 * ∑ P, ((curlMat (d := d) (s := s) (N := N)) *ᵥ ext0 y) P ^ 2
    by ring]
  exact wilson_quad_approx hβ hp hpβ (ext0 y) hA

/-- **Haar-Jacobian part of `quad_approx`** (given the gnomonic density, Step 2):
`0 ≤ −logHaarJac ≤ 6 |links| s²p²/β` on the box. -/
theorem logHaarJac_bound {β p : ℝ} (hβ : 0 < β) (At : AdjForm d s N → ℝ) (hA : ∀ q, |At q| ≤ p) :
    0 ≤ -logHaarJac (1 / Real.sqrt β) (fun q => (s : ℝ) * At q) ∧
      -logHaarJac (1 / Real.sqrt β) (fun q => (s : ℝ) * At q) ≤
        6 * (Fintype.card (Link d s N) : ℝ) * ((s : ℝ) ^ 2 * p ^ 2 / β) := by
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hs0 : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have hterm : ∀ ℓ : Link d s N, 0 ≤ ∑ α : Fin 3, (1 / Real.sqrt β * ((s : ℝ) * At (ℓ, α))) ^ 2 ∧
      ∑ α : Fin 3, (1 / Real.sqrt β * ((s : ℝ) * At (ℓ, α))) ^ 2 ≤ 3 * ((s : ℝ) ^ 2 * p ^ 2 / β) := by
    intro ℓ
    refine ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
    have hc : ∀ α : Fin 3, (1 / Real.sqrt β * ((s : ℝ) * At (ℓ, α))) ^ 2 ≤ (s : ℝ) ^ 2 * p ^ 2 / β :=
      fun α => by
        rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hβ.le, one_pow]
        have h2 : At (ℓ, α) ^ 2 ≤ p ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hA _) 2
        have : (1 : ℝ) / β * ((s : ℝ) ^ 2 * At (ℓ, α) ^ 2) = (s : ℝ) ^ 2 * At (ℓ, α) ^ 2 / β := by ring
        rw [this, div_le_div_iff_of_pos_right hβ]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    rw [Fin.sum_univ_three]; linarith [hc 0, hc 1, hc 2]
  unfold logHaarJac
  simp only [neg_mul, neg_neg]
  constructor
  · refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun ℓ _ => Real.log_nonneg ?_)
    linarith [(hterm ℓ).1]
  · calc 2 * ∑ ℓ : Link d s N, Real.log (1 + ∑ α : Fin 3, (1 / Real.sqrt β * ((s : ℝ) * At (ℓ, α))) ^ 2)
        ≤ 2 * ∑ _ℓ : Link d s N, 3 * ((s : ℝ) ^ 2 * p ^ 2 / β) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ => ?_) (by norm_num)
          have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 + ∑ α : Fin 3,
            (1 / Real.sqrt β * ((s : ℝ) * At (ℓ, α))) ^ 2 by linarith [(hterm ℓ).1])
          linarith [(hterm ℓ).2]
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- The explicit small-field deviation of Stage 6 (Wilson cubic part + Haar Jacobian part):
`δ₆(β,p) = 42 |Λ| d² s³p³/√β + 6 |links| s²p²/β`. -/
noncomputable def delta6 (d s N : ℕ) [NeZero s] [NeZero N] (β p : ℝ) : ℝ :=
  42 * ((Fintype.card (Site d s N) : ℝ) * d * d) * ((s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β) +
    6 * (Fintype.card (Link d s N) : ℝ) * ((s : ℝ) ^ 2 * p ^ 2 / β)

open Filter Topology in
/-- **`δ₆(β, β^{1/8}) → 0`** (kernel-checked): along `p(β) = β^{1/8}` the cubic term is
`O(β^{−1/8})` and the Haar term `O(β^{−3/4})`. -/
theorem tendsto_delta6 :
    Tendsto (fun β : ℝ => delta6 d s N β (β ^ (1 / 8 : ℝ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun β : ℝ => β ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have h2 : Tendsto (fun β : ℝ => β ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have h := (h1.const_mul (42 * ((Fintype.card (Site d s N) : ℝ) * d * d) * (s : ℝ) ^ 3)).add
    (h2.const_mul (6 * (Fintype.card (Link d s N) : ℝ) * (s : ℝ) ^ 2))
  rw [mul_zero, mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  unfold delta6
  have e1 : (β ^ (1 / 8 : ℝ)) ^ 3 / Real.sqrt β = β ^ (-(1 / 8 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hβ.le, ← Real.rpow_sub hβ]
    norm_num
  have e2 : (β ^ (1 / 8 : ℝ)) ^ 2 / β = β ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ.le]
    have : β ^ ((1 / 8 : ℝ) * ((2 : ℕ) : ℝ)) / β = β ^ ((1 / 8 : ℝ) * ((2 : ℕ) : ℝ)) / β ^ (1 : ℝ) := by
      rw [Real.rpow_one]
    rw [this, ← Real.rpow_sub hβ]
    norm_num
  rw [mul_div_assoc, e1, mul_div_assoc, e2]
  ring

/-! ## Step 2: the Haar density in the gnomonic chart (precise statement, proof deferred) -/

/-- **Gnomonic Haar density (deferred lemma).**  The pushforward of `su2Haar` restricted to the
open upper hemisphere `{a0 > 0}` under `chartInv` has Lebesgue density
`(2π²)⁻¹ (1 + |v|²)^{−2}` on `ℝ³`.  (The constant: `∫_{ℝ³}(1+|v|²)^{−2} dv = π²` and the upper
hemisphere has Haar mass `½`.)  This is a standard fact; it is stated, not proved, and it is
not postulated: it enters only as an explicit hypothesis.  It covers only the upper hemisphere;
the lower half `{a0 < 0}` follows from `q ↦ −q` (left multiplication by the central element `−1`,
which preserves `su2Haar` by left invariance, maps the upper hemisphere onto the lower one, and
leaves `chartInv` unchanged, `chartInv_negQ`), so the lower restriction has the same pushforward
[written]; `{a0 = 0}` is Haar-null [written]. -/
def GnomonicHaarDensity : Prop :=
  Measure.map chartInv (su2Haar.restrict {q : SU2 | 0 < q.a0}) =
    volume.withDensity fun v : Fin 3 → ℝ =>
      ENNReal.ofReal ((2 * Real.pi ^ 2)⁻¹ * ((1 + ∑ α, v α ^ 2) ^ 2)⁻¹)

end MathIR.YM.BalabanStage6

#print axioms MathIR.YM.BalabanStage6.lreg_internal
#print axioms MathIR.YM.BalabanStage6.lreg_cross
#print axioms MathIR.YM.BalabanStage6.lreg_global
#print axioms MathIR.YM.BalabanStage6.axialK_quad
#print axioms MathIR.YM.BalabanStage6.curlMat_mulVec
#print axioms MathIR.YM.BalabanStage6.abs_ext0_le
#print axioms MathIR.YM.BalabanStage6.axialK_coercive
#print axioms MathIR.YM.BalabanStage6.axialK_posDef
#print axioms MathIR.YM.BalabanStage6.axCoerc_pos
#print axioms MathIR.YM.BalabanStage6.axialK_inv_diag_le
#print axioms MathIR.YM.BalabanStage6.axRef_eq
#print axioms MathIR.YM.BalabanStage6.axRef_smallField_compl
#print axioms MathIR.YM.BalabanStage6.refTail_le
#print axioms MathIR.YM.BalabanStage6.refTail_pos
#print axioms MathIR.YM.BalabanStage6.CoarseConditionedBridge.refTail_le_εL
#print axioms MathIR.YM.BalabanStage6.gaugeFix_of_tree
#print axioms MathIR.YM.BalabanStage6.one_sub_halfTr_plaqT_le
#print axioms MathIR.YM.BalabanStage6.qd_link_le_wilsonDev
#print axioms MathIR.YM.BalabanStage6.wilsonDev_ge_of_lowerHemi
#print axioms MathIR.YM.BalabanStage6.wilsonDev_ge_of_large
#print axioms MathIR.YM.BalabanStage6.condLaw5_le_of_wilsonDev
#print axioms MathIR.YM.BalabanStage6.condZ_one_ge
#print axioms MathIR.YM.BalabanStage6.Zlow_le_condZ
#print axioms MathIR.YM.BalabanStage6.hemi_le
#print axioms MathIR.YM.BalabanStage6.largeField_exact_le
#print axioms MathIR.YM.BalabanStage6.coarseConditionedBridge_of_density
#print axioms MathIR.YM.BalabanStage6.tendsto_eps6
#print axioms MathIR.YM.BalabanStage6.eventually_spβ
#print axioms MathIR.YM.BalabanStage6.stage6_bridge_eventually
#print axioms MathIR.YM.BalabanStage6.plaq_chart_a0
#print axioms MathIR.YM.BalabanStage6.plaq_taylor
#print axioms MathIR.YM.BalabanStage6.hasDerivAt_plaqChartHalfTr_update_first
#print axioms MathIR.YM.BalabanStage6.abs_deriv_plaqChartHalfTr_add_axial_le
#print axioms MathIR.YM.BalabanStage6.abs_deriv_plaqChartSignedHalfTr_add_axial_le
#print axioms MathIR.YM.BalabanStage6.wilson_quad_approx
#print axioms MathIR.YM.BalabanStage6.wilson_quad_approx_free
#print axioms MathIR.YM.BalabanStage6.logHaarJac_bound
#print axioms MathIR.YM.BalabanStage6.tendsto_delta6
