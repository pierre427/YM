/-
  MathIR/YM/BalabanStage9ExteriorBridge.lean
  ------------------------------------------
  Bałaban programme, Stage 9 (bridge round 2, 2026-12-02).  Toolchain: the `math_ir` package's
  `leanprover/lean4:v4.32.0`, Mathlib.
  Imports (not edited): `BalabanStage8LocalBridge` (hence Stages 2–7).
  Report: `ym_bridge_round2/BALABAN_STAGE9_REPORT.md`.

  Goal: the first exterior-uniform small-field statement.  Stage 8 proved the local (one-block)
  bridge only at the trivial exterior `e ≡ 1`, a null and atypical exterior.  Here the bridge is
  proved UNIFORMLY over a set of exteriors `G_p(q)` whose probability under the exact
  coarse-conditioned law tends to `1`.

  Kernel-checked (axioms `propext, Classical.choice, Quot.sound` only):
  A. `ExtSmall β p q` (`G_p(q)`): every exterior free link has `a₀ > 0` and chart coordinates
     `|(√β/s) chartInv(e_ℓ)_α| ≤ p` (link units: `≤ s p/√β`).  `merge_lift_eq`: the block glued
     to such an exterior is a sign-lift of the full coordinate vector `Y(y,e) = (y, ũ(e))`.
  B. STEPS 1+3.  `wilson_quad_diff_loc`: Taylor bound for a DIFFERENCE of two small
     configurations agreeing off the block (Taylor expansion of each configuration about the
     identity; the non-touching terms cancel).
     `quad_split`, `quadE_bound`: `β(S(y,e) − S(0,e)) = ½⟨y,K_q y⟩ − ⟨h(e),y⟩ + R`,
     `|R| ≤ 2·42·4d|q|·s³P³/√β`, with the linear term `h(e) = −(K ũ(e))|_q`.  The reference
     precision is `K_q` for all `e`; the covariant correction is bounded in the cubic
     remainder `R`.  Hence the `K_coercive` and `mean` fields of `LocalBridgeE` carry no
     e-dependent content; all the e-dependent content is in `hemi` and `cmp`.
  C. STEP 2.  `mE = K_q⁻¹ h(e)`, `Kq_mE`, `complete_square`, `abs_mE_le`:
     `|m(e)_i| ≤ M(d,s) p`, `M = √(3 d s^d)·16 d s²/c_loc` (N-uniform; via the row bound
     `axialK_row_abs_le`: `∑_j |K_ij| ≤ 16 d s²`).
  D. STEP 4.  `foldE_bounds`: `1 ≤ fold_e ≤ (1 + e^{−β/K_f})^{|q|}`.  `locLawE_density`,
     `wE_eq` (`w_e = r(e) e^{−V_e}` exactly; `r(e)` uses only `Z_q(e)`), `VE_bound`
     (`|V_e| ≤ δ_E(β,P)` on the box `|y_i| ≤ P`), reference = `gaussE = N(m(e), K_q⁻¹)`
     (Mathlib's `multivariateGaussian` with mean `m(e)`; `gaussE_eq_withDensity`).
  E. LARGE FIELD.  `qd_link_le_Tloc`: nonlinear regularity with a small exterior,
     `‖W_ℓ − 1‖ ≤ regConst(√(2T_q) + 4ε)` (`T_q` = action of the plaquettes touching the block);
     `Tloc_ge_of_bad`; `specZE_ge` (block normaliser with the exterior near `1`; the far factor
     `e^{−βF_far(e)}` cancels); `largeFieldE_le`, `hemiE_le`, `gaussE_tail_le`.
  F. STEP 6.  `LocalBridgeE`, `localBridgeE_at` (every `N`, every block, every `e ∈ G_p(q)`,
     constants functions of `(d,s,β,p)` only).  HEADLINE `localBridge_uniform`: one β-threshold
     for all `N`, all blocks, all `e ∈ G_{β^{1/8}}(q)`; `δ_E, ε_E → 0`; and
     `tendsto_extSmall_prob`: for each fixed `N` and block, `P(ext W ∈ G_{β^{1/8}}(q)) → 1`
     under `condLaw5 β 1` (`extSmall_prob_ge`: `≥ 1 − ε_hemi − ε_large`, Stage 6 bounds).

  classification: derived_lemma.  Classical.
  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - The exterior set `G_p(q)` constrains EVERY exterior free link of the torus, not only the
    block's boundary.  The bridge constants `δ_E, ε_E` are N-uniform, but the probability bound
    for `G_p(q)` (Stage 6's `epsHemi`, `epsLargeExact`, through `Zlow`) depends on `N`: the
    statement `P(G) → 1` is for each fixed `N`, not uniform in `N` (at fixed `β` it is expected
    to go to `0` as `N → ∞`, since `G` constrains every link of the torus; not proved).  So the
    N-uniform bridge sits on sets whose measure is not N-uniform.  The Taylor and fold steps
    need only the collar links; the large-field regularity step (`qd_link_le_Tloc`, via the
    global `balaban_regularity`) and `abs_fullY_le` as stated use every exterior link.  A
    boundary-only set would need a block-local nonabelian regularity lemma and a local
    (DLR-based) large-field estimate; neither is proved.
  - "Positive measure" is proved only through `P(G) → 1` (so positive for all large `β`); no
    bound for small `β`.  The measure is the coarse-conditioned law `condLaw5 β 1` (coarse
    field `≡ 1`, axis links `1`), the law with respect to which `specK` is DLR-consistent; the
    full Wilson measure and a non-trivial coarse field are not treated.
  - `K_q(e)` is NOT the exact Hessian at the background: the e-dependent (commutator) part of
    the boundary plaquettes is bounded inside the cubic Taylor remainder, uniformly on the set.
    The linear term `h(e)` is the linearised (abelian) cross term.
  - The constants are astronomically weak: `M(4,2) ≈ 1.0·10⁸`, box scale `A ≈ 2.0·10⁸`; the
    bridge is informative at `p = β^{1/8}` only for `β ≳ 10^{254}` (numerical, report §5).
  - Continuity of `e ↦ specK e` is not proved; it is not needed: the bound holds at EVERY
    `e ∈ G_p(q)`, so it holds for a.e. exterior in `G_p(q)` for any version of the conditional
    law that agrees with `specK` a.e. (uniqueness of versions is not formalised here).
  - Single scale, one block.  No cluster expansion combining blocks; no RG step, induction,
    UV stability or mass gap.
  - Does NOT verify `src/mlx2/` inference runtime code (`scope: "mlx2_runtime"` is separate).
-/
import MathIR.YM.BalabanStage8LocalBridge

set_option maxHeartbeats 1000000
set_option autoImplicit false

open scoped BigOperators ENNReal Matrix
open Finset
open MeasureTheory ProbabilityTheory

namespace MathIR.YM.BalabanStage9

open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage3BackgroundField
open MathIR.YM.BalabanStage4Regularity
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage6
open MathIR.YM.BalabanStage7
open MathIR.YM.BalabanStage8
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar

variable {d s N : ℕ} [NeZero s] [NeZero N]

/-! ## Part A. Exterior chart coordinates, the full coordinate vector, the covariant split -/

/-- The free link (as an element of `FL`) carrying a free coordinate. -/
def flOf (i : FreeIdx d s N) : FL d s N := ⟨⟨i.1.1, i.2.1⟩, i.2.2⟩

/-- **Exterior chart coordinates** (block units): `ũ_{ℓ,α} = (√β/s) chartInv(e_ℓ)_α` on free links
outside the block, `0` on the block's own coordinates. -/
noncomputable def extU (β : ℝ) (q : Block d N) (e : EL d s N q → SU2) : FreeIdx d s N → ℝ :=
  fun i => if h : blk i.1.1.1 = q then 0 else Real.sqrt β / s * chartInv (e ⟨flOf i, h⟩) i.1.2

/-- **The small-field exterior set** `G_p(q)`: every exterior free link is in the open upper
hemisphere and its chart coordinates (block units) are at most `p`.  In link units this is
`|chartInv(e_ℓ)_α| ≤ ε := s p/√β`. -/
def ExtSmall (β p : ℝ) (q : Block d N) : Set (EL d s N q → SU2) :=
  {e | ∀ c, 0 < (e c).a0 ∧ ∀ α, |Real.sqrt β / s * chartInv (e c) α| ≤ p}

/-- The full free-coordinate vector: block coordinates `y`, exterior coordinates `ũ(e)`. -/
noncomputable def fullY (β : ℝ) (q : Block d N) (y : EuclideanSpace ℝ (FreeIdxB d s N q))
    (e : EL d s N q → SU2) : EuclideanSpace ℝ (FreeIdx d s N) :=
  WithLp.toLp 2 fun i => extY q y.ofLp i + extU β q e i

theorem abs_extU_le {β p : ℝ} (hp : 0 ≤ p) (q : Block d N) {e : EL d s N q → SU2}
    (he : e ∈ ExtSmall β p q) (i : FreeIdx d s N) : |extU β q e i| ≤ p := by
  unfold extU; split_ifs with h
  · simpa using hp
  · exact (he _).2 _

theorem abs_fullY_le {β p P : ℝ} (hp : 0 ≤ p) (hpP : p ≤ P) (q : Block d N)
    {e : EL d s N q → SU2} (he : e ∈ ExtSmall β p q)
    {y : EuclideanSpace ℝ (FreeIdxB d s N q)} (hy : ∀ i, |y.ofLp i| ≤ P) (i : FreeIdx d s N) :
    |(fullY β q y e).ofLp i| ≤ P := by
  simp only [fullY]
  by_cases h : blk i.1.1.1 = q
  · simp only [extY, extU, dif_pos h, add_zero]; exact hy _
  · simp only [extY, dif_neg h, zero_add]
    exact (abs_extU_le hp q he i).trans hpP

/-- **The block glued to a small-field exterior is a sign-lift of the full coordinate vector.**
For every exterior in the open upper hemisphere, `merge(lift_σ(v(y)), e) = cfg_σ(Y(y,e))`. -/
theorem merge_lift_eq {β : ℝ} (hβ : 0 < β) (q : Block d N) {e : EL d s N q → SU2}
    (he : ∀ c, 0 < (e c).a0) (σ : BL d s N q → Bool) (y : EuclideanSpace ℝ (FreeIdxB d s N q)) :
    merge q (liftAll σ (vY β q y)) e = cfgσ β (extσ q σ) (fullY β q y e) := by
  have hsβ : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  have hs : (s : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
  unfold merge cfgσ
  congr 1
  funext c
  by_cases h : blk c.1.1.1 = q
  · simp only [eSplitB, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_pos h, liftAll, extσ]
    congr 1
    funext α
    simp only [vY, JB_apply, vX, Jfree_apply, PiLp.smul_apply, smul_eq_mul, fullY, extY, extU]
    rw [dif_pos h, dif_pos h, add_zero]; rfl
  · simp only [eSplitB, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_neg h, liftAll, extσ,
      lift, if_true]
    have : vX β (fullY β q y e) c = chartInv (e ⟨c, h⟩) := by
      funext α
      simp only [vX, Jfree_apply, PiLp.smul_apply, smul_eq_mul, fullY, extY, extU]
      rw [dif_neg h, dif_neg h, zero_add]
      simp only [flOf]
      field_simp
    rw [this, chartQ_chartInv (he _)]

/-! ## Part B. The quadratic part with a non-trivial exterior (Step 1 and Step 3) -/

omit [NeZero s] [NeZero N] in
theorem fineCfg_congr {β : ℝ} (At At' : AdjForm d s N → ℝ) (ℓ : Link d s N)
    (h : ∀ α, At (ℓ, α) = At' (ℓ, α)) : fineCfg β At ℓ = fineCfg β At' ℓ := by
  rw [fineCfg_apply, fineCfg_apply]; simp only [h]

/-- **Local Wilson Taylor bound for a DIFFERENCE of configurations.**  If `At` and `At'` agree
off a set of links `Bs` and both lie in the box `|·| ≤ p`, then
`|β(S(W(At)) − S(W(At'))) − (s²/2)(‖dAt‖² − ‖dAt'‖²)| ≤ 2·42·4d|Bs|·s³p³/√β`.
Only plaquettes touching `Bs` contribute; the two configurations may be arbitrary (small) away
from `Bs`: each configuration is Taylor-expanded about the identity and the non-touching terms
cancel. -/
theorem wilson_quad_diff_loc {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p)
    (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β) (At At' : AdjForm d s N → ℝ)
    (hA : ∀ r, |At r| ≤ p) (hA' : ∀ r, |At' r| ≤ p)
    (Bs : Finset (Link d s N)) (hB : ∀ ℓ α, ℓ ∉ Bs → At (ℓ, α) = At' (ℓ, α)) :
    |β * (wilsonDev (fineCfg (d := d) (s := s) (N := N) β At) - wilsonDev (fineCfg β At')) -
        ((s : ℝ) ^ 2 / 2 * ∑ P, ((curlMat (d := d) (s := s) (N := N)) *ᵥ At) P ^ 2 -
          (s : ℝ) ^ 2 / 2 * ∑ P, ((curlMat (d := d) (s := s) (N := N)) *ᵥ At') P ^ 2)| ≤
      2 * (42 * ((s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β)) * (4 * d * Bs.card) := by
  set E := (s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β with hE
  set term : (AdjForm d s N → ℝ) → Site d s N → Fin d → Fin d → ℝ := fun B x μ ν =>
    β * (if μ < ν then 1 - SU2.halfTr (plaqT (fineCfg β B) x μ ν) else 0) -
        (s : ℝ) ^ 2 / 2 * ∑ α : Fin 3, ((curlMat (d := d) (s := s) (N := N)) *ᵥ B) ((x, μ, ν), α) ^ 2
    with hterm
  have hzero : ∀ x μ ν, (∀ k, linkPos x μ ν k ∉ Bs) → |term At x μ ν - term At' x μ ν| = 0 := by
    intro x μ ν hk
    have hAt : ∀ k α, At (linkPos x μ ν k, α) = At' (linkPos x μ ν k, α) := fun k α => hB _ α (hk k)
    have hc : ∀ α, ((curlMat (d := d) (s := s) (N := N)) *ᵥ At) ((x, μ, ν), α) =
        ((curlMat (d := d) (s := s) (N := N)) *ᵥ At') ((x, μ, ν), α) := by
      intro α
      have e0 := hAt 0 α; have e1 := hAt 1 α; have e2 := hAt 2 α; have e3 := hAt 3 α
      simp only [linkPos, plaqPos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at e0 e1 e2 e3
      rw [curlMat_mulVec, curlMat_mulVec, e0, e1, e2, e3]
    have hpl : plaqT (fineCfg β At) x μ ν = plaqT (fineCfg β At') x μ ν :=
      plaqT_congr _ _ x μ ν fun k => fineCfg_congr At At' _ (hAt k)
    simp only [hterm, hc, hpl, sub_self, abs_zero]
  have hbd : ∀ x μ ν, |term At x μ ν - term At' x μ ν| ≤ 2 * (42 * E) := by
    intro x μ ν
    have h1 := plaq_term_le hβ hp hpβ At hA x μ ν
    have h2 := plaq_term_le hβ hp hpβ At' hA' x μ ν
    have := abs_sub (term At x μ ν) (term At' x μ ν)
    simp only [hterm] at this ⊢
    linarith
  have hsplit : ∀ B : AdjForm d s N → ℝ, ∑ P, ((curlMat (d := d) (s := s) (N := N)) *ᵥ B) P ^ 2 =
      ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d,
        ∑ α : Fin 3, ((curlMat (d := d) (s := s) (N := N)) *ᵥ B) ((x, μ, ν), α) ^ 2 := by
    intro B
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
  have hdecomp : ∀ B : AdjForm d s N → ℝ, β * wilsonDev (fineCfg (d := d) (s := s) (N := N) β B) -
      (s : ℝ) ^ 2 / 2 * ∑ P, ((curlMat (d := d) (s := s) (N := N)) *ᵥ B) P ^ 2 =
      ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d, term B x μ ν := by
    intro B
    rw [hsplit, wilsonDev, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have e : β * (wilsonDev (fineCfg (d := d) (s := s) (N := N) β At) - wilsonDev (fineCfg β At')) -
        ((s : ℝ) ^ 2 / 2 * ∑ P, ((curlMat (d := d) (s := s) (N := N)) *ᵥ At) P ^ 2 -
          (s : ℝ) ^ 2 / 2 * ∑ P, ((curlMat (d := d) (s := s) (N := N)) *ᵥ At') P ^ 2) =
      ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d, (term At x μ ν - term At' x μ ν) := by
    simp only [Finset.sum_sub_distrib]
    rw [← hdecomp At, ← hdecomp At']; ring
  rw [e]
  calc |∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d, (term At x μ ν - term At' x μ ν)|
      ≤ ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d, |term At x μ ν - term At' x μ ν| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ 2 * (42 * E) * (4 * d * Bs.card) :=
        sum_touch_le Bs (fun x μ ν => |term At x μ ν - term At' x μ ν|) (by positivity) hbd hzero

/-- `K` is symmetric. -/
theorem axialK_transpose : (axialK (d := d) (s := s) (N := N)).transpose = axialK := by
  simp [axialK, Matrix.transpose_submatrix, Matrix.transpose_mul, Matrix.transpose_smul]

theorem Kq_transpose (q : Block d N) : (Kq d s N q).transpose = Kq d s N q := by
  rw [Kq, Matrix.transpose_submatrix, axialK_transpose]

theorem dot_mulVec_symm {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (hM : M.transpose = M)
    (a b : ι → ℝ) : b ⬝ᵥ (M *ᵥ a) = a ⬝ᵥ (M *ᵥ b) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM, dotProduct_comm]

theorem quad_add {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (hM : M.transpose = M) (a b : ι → ℝ) :
    (a + b) ⬝ᵥ (M *ᵥ (a + b)) = a ⬝ᵥ (M *ᵥ a) + 2 * (a ⬝ᵥ (M *ᵥ b)) + b ⬝ᵥ (M *ᵥ b) := by
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, dot_mulVec_symm M hM a b]
  ring

theorem quad_sub {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (hM : M.transpose = M) (a b : ι → ℝ) :
    (a - b) ⬝ᵥ (M *ᵥ (a - b)) = a ⬝ᵥ (M *ᵥ a) - 2 * (a ⬝ᵥ (M *ᵥ b)) + b ⬝ᵥ (M *ᵥ b) := by
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, dot_mulVec_symm M hM a b]
  ring

/-- **The linear term** `h(e)_i = −(K ũ(e))_i` on the block's coordinates: the cross term of the
quadratic form between the block and its exterior. -/
noncomputable def hE (β : ℝ) (q : Block d N) (e : EL d s N q → SU2) : FreeIdxB d s N q → ℝ :=
  fun i => -(((axialK (d := d) (s := s) (N := N)) *ᵥ extU β q e) i.1)

/-- **The shifted mean** `m(e) = K_q⁻¹ h(e)`. -/
noncomputable def mE (β : ℝ) (q : Block d N) (e : EL d s N q → SU2) : FreeIdxB d s N q → ℝ :=
  (Kq d s N q)⁻¹ *ᵥ hE β q e

theorem Kq_isUnit (q : Block d N) : IsUnit (Kq d s N q).det := (Kq_posDef q).det_pos.ne'.isUnit

theorem Kq_mE (β : ℝ) (q : Block d N) (e : EL d s N q → SU2) :
    Kq d s N q *ᵥ mE β q e = hE β q e := by
  rw [mE, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Kq_isUnit q), Matrix.one_mulVec]

theorem extY_dot (q : Block d N) (y : FreeIdxB d s N q → ℝ) (v : FreeIdx d s N → ℝ) :
    extY q y ⬝ᵥ v = ∑ i : FreeIdxB d s N q, y i * v i.1 := by
  simp only [dotProduct]
  rw [← sum_dite_blk q (fun i => y i * v i.1)]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [extY]; split_ifs <;> simp

/-- **The exact covariant split of the quadratic form.**
`½⟨Y(y,e), K Y(y,e)⟩ − ½⟨Y(0,e), K Y(0,e)⟩ = ½⟨y, K_q y⟩ − ⟨h(e), y⟩`. -/
theorem quad_split (β : ℝ) (q : Block d N) (y : FreeIdxB d s N q → ℝ) (e : EL d s N q → SU2) :
    (1 / 2) * ((extY q y + extU β q e) ⬝ᵥ ((axialK (d := d) (s := s) (N := N)) *ᵥ
        (extY q y + extU β q e))) -
      (1 / 2) * (extU β q e ⬝ᵥ ((axialK (d := d) (s := s) (N := N)) *ᵥ extU β q e)) =
      (1 / 2) * (y ⬝ᵥ (Kq d s N q *ᵥ y)) - hE β q e ⬝ᵥ y := by
  rw [quad_add _ axialK_transpose, ← Kq_quad, extY_dot]
  simp only [hE, dotProduct]
  have : ∑ x : FreeIdxB d s N q, -((axialK (d := d) (s := s) (N := N)) *ᵥ extU β q e) x.1 * y x =
      -∑ i : FreeIdxB d s N q, y i * ((axialK (d := d) (s := s) (N := N)) *ᵥ extU β q e) i.1 := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; ring
  rw [this]; ring

/-- Completing the square around the shifted mean:
`½⟨y,K_q y⟩ − ⟨h,y⟩ = ½⟨y−m, K_q(y−m)⟩ − ½⟨m, K_q m⟩`. -/
theorem complete_square (β : ℝ) (q : Block d N) (y : FreeIdxB d s N q → ℝ) (e : EL d s N q → SU2) :
    (1 / 2) * (y ⬝ᵥ (Kq d s N q *ᵥ y)) - hE β q e ⬝ᵥ y =
      (1 / 2) * ((y - mE β q e) ⬝ᵥ (Kq d s N q *ᵥ (y - mE β q e))) -
        (1 / 2) * (mE β q e ⬝ᵥ (Kq d s N q *ᵥ mE β q e)) := by
  rw [quad_sub _ (Kq_transpose q), Kq_mE, dotProduct_comm (hE β q e)]
  ring

/-- The upper-hemisphere block action with exterior `e`. -/
noncomputable def SE (β : ℝ) (q : Block d N) (e : EL d s N q → SU2)
    (y : EuclideanSpace ℝ (FreeIdxB d s N q)) : ℝ :=
  wilsonDev (merge q (liftAll (fun _ => true) (vY β q y)) e)

theorem SE_eq {β : ℝ} (hβ : 0 < β) (q : Block d N) {e : EL d s N q → SU2} (he : ∀ c, 0 < (e c).a0)
    (y : EuclideanSpace ℝ (FreeIdxB d s N q)) :
    SE β q e y = wilsonDev (fineCfg β (ext0 (fun i => extY q y.ofLp i + extU β q e i))) := by
  rw [SE, merge_lift_eq hβ q he, extσ_true, cfgσ_allTrue]; rfl

theorem extY_zero (q : Block d N) : extY (d := d) (s := s) (N := N) q 0 = 0 := by
  funext i; simp [extY]

/-- **STEPS 1 + 3: the block's conditional log-density, quadratic part, uniform over small-field
exteriors.**  For `e ∈ G_p(q)`, `|y_i| ≤ P`, `p ≤ P`, `144 s²P² ≤ β`:
`|β(S(y,e) − S(0,e)) − (½⟨y,K_q y⟩ − ⟨h(e),y⟩)| ≤ 2·42·4d|q|·s³P³/√β`.
The reference precision is `K_q` for all `e`; the covariant correction (the commutator terms
of the boundary plaquettes) is cubic in the angles and is bounded in this remainder. -/
theorem quadE_bound {β p P : ℝ} (hβ : 0 < β) (hp : 0 ≤ p) (hpP : p ≤ P)
    (hPβ : 144 * ((s : ℝ) ^ 2 * P ^ 2) ≤ β) (q : Block d N) {e : EL d s N q → SU2}
    (he : e ∈ ExtSmall β p q) {y : EuclideanSpace ℝ (FreeIdxB d s N q)} (hy : ∀ i, |y.ofLp i| ≤ P) :
    |β * (SE β q e y - SE β q e 0) -
        ((1 / 2) * (y.ofLp ⬝ᵥ (Kq d s N q *ᵥ y.ofLp)) - hE β q e ⬝ᵥ y.ofLp)| ≤
      2 * (42 * ((s : ℝ) ^ 3 * P ^ 3 / Real.sqrt β)) * (4 * d * Fintype.card (BL d s N q)) := by
  have hP : 0 ≤ P := hp.trans hpP
  have he0 : ∀ c, 0 < (e c).a0 := fun c => (he c).1
  have hY := abs_fullY_le hp hpP q he hy
  have hY0 := abs_fullY_le (y := 0) hp hpP q he (fun i => by simpa using hP)
  have hA : ∀ r, |ext0 (fun i => extY q y.ofLp i + extU β q e i) r| ≤ P := fun r => by
    unfold ext0; split_ifs
    · exact hY _
    · simpa using hP
  have hA0 : ∀ r, |ext0 (fun i => extY q (0 : EuclideanSpace ℝ (FreeIdxB d s N q)).ofLp i +
      extU β q e i) r| ≤ P := fun r => by
    unfold ext0; split_ifs
    · exact hY0 _
    · simpa using hP
  have hB : ∀ ℓ α, ℓ ∉ Bset d s N q →
      ext0 (fun i => extY q y.ofLp i + extU β q e i) (ℓ, α) =
        ext0 (fun i => extY q (0 : EuclideanSpace ℝ (FreeIdxB d s N q)).ofLp i + extU β q e i) (ℓ, α) := by
    intro ℓ α hℓ
    simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
    unfold ext0
    split_ifs with hf
    · have hb : ¬ blk ℓ.1 = q := fun hb => hℓ ⟨hf, hb⟩
      simp [extY, hb]
    · rfl
  have h := wilson_quad_diff_loc hβ hP hPβ _ _ hA hA0 (Bset d s N q) hB
  rw [card_Bset] at h
  rw [SE_eq hβ q he0, SE_eq hβ q he0]
  have hq1 := axialK_quad (d := d) (s := s) (N := N) (fun i => extY q y.ofLp i + extU β q e i)
  have hq0 := axialK_quad (d := d) (s := s) (N := N)
    (fun i => extY q (0 : EuclideanSpace ℝ (FreeIdxB d s N q)).ofLp i + extU β q e i)
  have hsplit := quad_split β q y.ofLp e
  have e0 : (fun i => extY q (0 : EuclideanSpace ℝ (FreeIdxB d s N q)).ofLp i + extU β q e i) =
      extU β q e := by
    funext i; simp [extY]
  have e1 : (fun i => extY q y.ofLp i + extU β q e i) = extY q y.ofLp + extU β q e := rfl
  rw [e0] at hq0 h ⊢
  rw [e1] at hq1 h ⊢
  rw [← hsplit]
  have k : (s : ℝ) ^ 2 / 2 * ∑ P, ((curlMat (d := d) (s := s) (N := N)) *ᵥ ext0 (extY q y.ofLp + extU β q e)) P ^ 2 -
      (s : ℝ) ^ 2 / 2 * ∑ P, ((curlMat (d := d) (s := s) (N := N)) *ᵥ ext0 (extU β q e)) P ^ 2 =
      (1 / 2) * ((extY q y.ofLp + extU β q e) ⬝ᵥ ((axialK (d := d) (s := s) (N := N)) *ᵥ
        (extY q y.ofLp + extU β q e))) -
      (1 / 2) * (extU β q e ⬝ᵥ ((axialK (d := d) (s := s) (N := N)) *ᵥ extU β q e)) := by
    rw [hq1, hq0]; ring
  rw [← k]; exact h


/-! ## Part C. The mean shift `m(e)`: an explicit, N-uniform bound (Step 2) -/

/-- Row ℓ¹ bound of `K`, N-uniform: `∑_j |K_ij| ≤ 16 d s²`. -/
theorem axialK_row_abs_le (i : FreeIdx d s N) :
    ∑ j : FreeIdx d s N, |axialK (d := d) (s := s) (N := N) i j| ≤ 16 * d * (s : ℝ) ^ 2 := by
  set a : (Site d s N × Fin d × Fin d) × Fin 3 → AdjForm d s N → ℝ :=
    fun P q => |curlMat (d := d) (s := s) (N := N) P q| with ha
  have ha0 : ∀ P q, 0 ≤ a P q := fun P q => abs_nonneg _
  have hK : ∀ j : FreeIdx d s N, |axialK (d := d) (s := s) (N := N) i j| ≤
      (s : ℝ) ^ 2 * ∑ P, a P i.1 * a P j.1 := by
    intro j
    rw [axialK_apply, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    simp only [ha, abs_mul]
  have hcol : ∀ P, ∑ j : FreeIdx d s N, a P j.1 ≤ 4 := by
    intro P
    refine le_trans ?_ (sum_abs_curlMat_col P)
    rw [← Fintype.sum_subtype_add_sum_subtype (fun p : AdjForm d s N => IsFree p.1)
      (fun q => |curlMat (d := d) (s := s) (N := N) P q|)]
    have : 0 ≤ ∑ a : {a : AdjForm d s N // ¬ IsFree a.1},
        |curlMat (d := d) (s := s) (N := N) P a.1| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    simp only [ha]
    linarith
  have hrow : ∑ P, a P i.1 ≤ 4 * d := sum_abs_curlMat_row i.1
  calc ∑ j : FreeIdx d s N, |axialK (d := d) (s := s) (N := N) i j|
      ≤ ∑ j : FreeIdx d s N, (s : ℝ) ^ 2 * ∑ P, a P i.1 * a P j.1 := Finset.sum_le_sum fun j _ => hK j
    _ = (s : ℝ) ^ 2 * ∑ P, a P i.1 * ∑ j : FreeIdx d s N, a P j.1 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [Finset.mul_sum]
    _ ≤ (s : ℝ) ^ 2 * ∑ P, a P i.1 * 4 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun P _ =>
          mul_le_mul_of_nonneg_left (hcol P) (ha0 _ _)) (by positivity)
    _ ≤ (s : ℝ) ^ 2 * (4 * d * 4) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrow (by norm_num))
          (by positivity)
    _ = _ := by ring

/-- `|h(e)_i| ≤ 16 d s² p` on the small-field exterior set. -/
theorem abs_hE_le {β p : ℝ} (hp : 0 ≤ p) (q : Block d N) {e : EL d s N q → SU2}
    (he : e ∈ ExtSmall β p q) (i : FreeIdxB d s N q) :
    |hE β q e i| ≤ 16 * d * (s : ℝ) ^ 2 * p := by
  simp only [hE, abs_neg, Matrix.mulVec, dotProduct]
  calc |∑ j, axialK (d := d) (s := s) (N := N) i.1 j * extU β q e j|
      ≤ ∑ j, |axialK (d := d) (s := s) (N := N) i.1 j| * p := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_extU_le hp q he j) (abs_nonneg _)
    _ = (∑ j, |axialK (d := d) (s := s) (N := N) i.1 j|) * p := by rw [Finset.sum_mul]
    _ ≤ 16 * d * (s : ℝ) ^ 2 * p := mul_le_mul_of_nonneg_right (axialK_row_abs_le i.1) hp

/-- The mean-shift constant `M(d,s) = √(3 d s^d) · 16 d s² / c_loc(d,s)` (independent of `N`). -/
noncomputable def meanConst (d s : ℕ) : ℝ :=
  Real.sqrt (3 * (d * (s : ℝ) ^ d)) * (16 * d * (s : ℝ) ^ 2) / coercLoc d s

/-- **STEP 2 (mean bound, N-uniform):** on `G_p(q)`, every component of the shifted mean obeys
`|m(e)_i| ≤ M(d,s) · p`. -/
theorem abs_mE_le (hs : 2 ≤ s) (hd : 2 ≤ d) {β p : ℝ} (hp : 0 ≤ p) (q : Block d N)
    {e : EL d s N q → SU2} (he : e ∈ ExtSmall β p q) (i : FreeIdxB d s N q) :
    |mE β q e i| ≤ meanConst d s * p := by
  have hc := coercLoc_pos hs hd
  set m := mE β q e with hm
  set h := hE β q e with hh
  set Sm := ∑ j, m j ^ 2 with hSm
  set Sh := ∑ j, h j ^ 2 with hSh
  have hSm0 : 0 ≤ Sm := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSh0 : 0 ≤ Sh := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- coercivity and Cauchy–Schwarz: c Sm ≤ ⟨m,h⟩ ≤ √Sm √Sh
  have h1 : coercLoc d s * Sm ≤ m ⬝ᵥ h := by
    have := Kq_coercive q m
    rwa [Kq_mE] at this
  have h2 : (m ⬝ᵥ h) ^ 2 ≤ Sm * Sh := by
    simp only [dotProduct, hSm, hSh]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 : coercLoc d s ^ 2 * Sm ≤ Sh := by
    rcases hSm0.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact hSh0
    · have : (coercLoc d s * Sm) ^ 2 ≤ Sm * Sh := by
        have hmh : 0 ≤ coercLoc d s * Sm := by positivity
        calc (coercLoc d s * Sm) ^ 2 ≤ (m ⬝ᵥ h) ^ 2 := pow_le_pow_left₀ hmh h1 2
          _ ≤ _ := h2
      have e : (coercLoc d s * Sm) ^ 2 = (coercLoc d s ^ 2 * Sm) * Sm := by ring
      rw [e, mul_comm Sm Sh] at this
      exact le_of_mul_le_mul_right this h0
  -- Sh ≤ |coords| (16 d s² p)²
  have hcard : (Fintype.card (FreeIdxB d s N q) : ℝ) ≤ 3 * (d * (s : ℝ) ^ d) := by
    rw [card_FreeIdxB]; push_cast
    have := card_BL_le (d := d) (s := s) (N := N) q
    linarith
  have h4 : Sh ≤ 3 * (d * (s : ℝ) ^ d) * (16 * d * (s : ℝ) ^ 2 * p) ^ 2 := by
    calc Sh ≤ ∑ _j : FreeIdxB d s N q, (16 * d * (s : ℝ) ^ 2 * p) ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_hE_le hp q he j) 2
      _ = (Fintype.card (FreeIdxB d s N q) : ℝ) * (16 * d * (s : ℝ) ^ 2 * p) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
  have h5 : m i ^ 2 ≤ Sm :=
    Finset.single_le_sum (f := fun j => m j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  -- m_i² ≤ (M p)²
  have h6 : m i ^ 2 ≤ (meanConst d s * p) ^ 2 := by
    have hsq : (meanConst d s * p) ^ 2 =
        3 * (d * (s : ℝ) ^ d) * (16 * d * (s : ℝ) ^ 2 * p) ^ 2 / coercLoc d s ^ 2 := by
      rw [meanConst, div_mul_eq_mul_div, div_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by positivity)]
      ring
    rw [hsq, le_div_iff₀ (by positivity)]
    nlinarith
  have hM : 0 ≤ meanConst d s * p := by unfold meanConst; positivity
  exact abs_le_of_sq_le_sq' h6 hM |> fun h => abs_le.mpr h

/-! ## Part D. Fold, exact density, the shifted reference Gaussian, and `w = r e^{−V}` (Step 4) -/

/-- Block fold sum with exterior `e`. -/
noncomputable def foldE (β : ℝ) (q : Block d N) (e : EL d s N q → SU2)
    (y : EuclideanSpace ℝ (FreeIdxB d s N q)) : ℝ :=
  ∑ σ : BL d s N q → Bool,
    Real.exp (-(β * (wilsonDev (merge q (liftAll σ (vY β q y)) e) - SE β q e y)))

/-- **STEP 4 (fold gap with the exterior near `1`):** on `G_p(q)` and the block box,
`1 ≤ fold ≤ (1 + e^{−β/K_f})^{|q|}`.  The ℤ/2 flips act on the block only; the exterior keeps
every plaquette in the region `½tr ≥ 1/2` because all its links are small. -/
theorem foldE_bounds (hs : 2 ≤ s) (hd : 2 ≤ d) {β p P : ℝ} (hβ : 0 < β) (hp : 0 ≤ p) (hpP : p ≤ P)
    (hPβ : 144 * ((s : ℝ) ^ 2 * P ^ 2) ≤ β) (q : Block d N) {e : EL d s N q → SU2}
    (he : e ∈ ExtSmall β p q) {y : EuclideanSpace ℝ (FreeIdxB d s N q)} (hy : ∀ i, |y.ofLp i| ≤ P) :
    1 ≤ foldE β q e y ∧
      foldE β q e y ≤ (1 + Real.exp (-(β / foldConst d s))) ^ Fintype.card (BL d s N q) := by
  have hP : 0 ≤ P := hp.trans hpP
  have hK := foldConst_pos (s := s) hs hd
  have he0 : ∀ c, 0 < (e c).a0 := fun c => (he c).1
  have hY := abs_fullY_le hp hpP q he hy
  set g : Bool → ℝ := fun b => if b then 1 else Real.exp (-(β / foldConst d s)) with hg
  have hS : ∀ σ : BL d s N q → Bool, wilsonDev (merge q (liftAll σ (vY β q y)) e) - SE β q e y =
      wilsonDev (cfgσ β (extσ q σ) (fullY β q y e)) - wilsonDev (cfgσ β allTrue (fullY β q y e)) := by
    intro σ
    rw [SE, merge_lift_eq hβ q he0, merge_lift_eq hβ q he0, extσ_true]
  constructor
  · have h1 : Real.exp (-(β * (wilsonDev (merge q (liftAll (fun _ => true) (vY β q y)) e) -
        SE β q e y))) = 1 := by simp [SE]
    rw [foldE, ← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : BL d s N q => true)), h1]
    linarith [Finset.sum_nonneg fun σ (_ : σ ∈ Finset.univ.erase (fun _ : BL d s N q => true)) =>
      (Real.exp_pos (-(β * (wilsonDev (merge q (liftAll σ (vY β q y)) e) - SE β q e y)))).le]
  · have hterm : ∀ σ : BL d s N q → Bool,
        Real.exp (-(β * (wilsonDev (merge q (liftAll σ (vY β q y)) e) - SE β q e y))) ≤
          ∏ c, g (σ c) := by
      intro σ
      rw [hS]
      have h1 := foldGap hβ hP hPβ (extσ q σ) hY hs hd
      rw [nFlip_extσ] at h1
      have h2 : ∏ c, g (σ c) = Real.exp (-(β / foldConst d s) *
          ∑ c : BL d s N q, if σ c then (0 : ℝ) else 1) := by
        rw [Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun c _ => ?_
        simp only [hg]; split_ifs <;> simp
      rw [h2]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left h1 hβ.le
      have e : -(β / foldConst d s) * (∑ c : BL d s N q, if σ c then (0 : ℝ) else 1) =
          -(β * ((∑ c : BL d s N q, if σ c then (0 : ℝ) else 1) / foldConst d s)) := by ring
      rw [e]; linarith
    unfold foldE
    refine (Finset.sum_le_sum fun σ _ => hterm σ).trans (le_of_eq ?_)
    rw [sum_univ_prod_bool]; simp [hg]

theorem foldE_pos (β : ℝ) (q : Block d N) (e : EL d s N q → SU2) (y) :
    0 < foldE (d := d) (s := s) (N := N) β q e y :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem specZE_toReal_pos (β : ℝ) (q : Block d N) (e : EL d s N q → SU2) :
    0 < (specZE β q e).toReal :=
  ENNReal.toReal_pos (specZE_ne β q e).1 (specZE_ne β q e).2

instance (β : ℝ) (q : Block d N) (e : EL d s N q → SU2) : IsProbabilityMeasure (specK β q e) := by
  constructor
  have h := lintegral_specK β q e (fun _ => 1) measurable_const
  simp only [lintegral_const, mul_one, one_mul] at h
  rw [h]
  exact ENNReal.inv_mul_cancel (specZE_ne β q e).1 (specZE_ne β q e).2

/-- **The chart law of the block given the exterior `e`.** -/
noncomputable def locLawE (β : ℝ) (q : Block d N) (e : EL d s N q → SU2) :
    Measure (EuclideanSpace ℝ (FreeIdxB d s N q)) :=
  (specK β q e).map (locChart β q)

instance (β : ℝ) (q : Block d N) (e : EL d s N q → SU2) : IsProbabilityMeasure (locLawE β q e) :=
  Measure.isProbabilityMeasure_map (measurable_locChart β q).aemeasurable

/-- The exact Lebesgue density of `locLawE` (block units). -/
noncomputable def mLocE (β : ℝ) (q : Block d N) (e : EL d s N q → SU2)
    (y : EuclideanSpace ℝ (FreeIdxB d s N q)) : ℝ :=
  (specZE β q e).toReal⁻¹ * jacB d s N β q *
    (∑ σ : BL d s N q → Bool, Real.exp (-(β * wilsonDev (merge q (liftAll σ (vY β q y)) e)))) *
    ∏ c, gnomDens (vY β q y c)

theorem measurable_mLocE (β : ℝ) (q : Block d N) (e : EL d s N q → SU2) :
    Measurable (mLocE β q e) :=
  (measurable_const.mul (Finset.measurable_sum _ fun σ _ => Real.measurable_exp.comp
    ((measurable_const.mul (continuous_wilsonDev.measurable.comp ((measurable_merge_left q e).comp
      ((measurable_liftAll σ).comp (measurable_vY β q))))).neg))).mul
    (Finset.measurable_prod _ fun c _ =>
      measurable_gnomDens.comp ((measurable_pi_apply c).comp (measurable_vY β q)))

theorem mLocE_nonneg (β : ℝ) (q : Block d N) (e : EL d s N q → SU2) (y) : 0 ≤ mLocE β q e y := by
  have := specZE_toReal_pos β q e
  unfold mLocE jacB
  refine mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun σ _ => (Real.exp_pos _).le))
    (Finset.prod_nonneg fun c _ => (gnomDens_pos _).le)

/-- **The exterior chart law as an explicit Lebesgue integral.** -/
theorem lintegral_locLawE {β : ℝ} (hβ : 0 < β) (q : Block d N) (e : EL d s N q → SU2)
    (F : EuclideanSpace ℝ (FreeIdxB d s N q) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ y, F y ∂locLawE β q e = ∫⁻ y, F y * ENNReal.ofReal (mLocE β q e y) := by
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  set G' : (BL d s N q → SU2) → ℝ≥0∞ := fun a => boltz β (merge q a e) * F (locChart β q a)
    with hG'def
  have hG' : Measurable G' :=
    (measurable_boltz_merge β q e).mul (hF.comp (measurable_locChart β q))
  rw [locLawE, lintegral_map hF (measurable_locChart β q)]
  refine (lintegral_specK β q e (fun a => F (locChart β q a))
      (hF.comp (measurable_locChart β q))).trans ?_
  rw [show ∫⁻ a, boltz β (merge q a e) * F (locChart β q a) ∂prodHaar (BL d s N q) =
    ∫⁻ a, G' a ∂Measure.pi (fun _ : BL d s N q => su2Haar) from rfl, lintegral_pi_su2Haar_chart G' hG']
  have hH : Measurable fun v : BL d s N q → Fin 3 → ℝ =>
      (∑ σ : BL d s N q → Bool, G' (liftAll σ v)) * gnomDensPi v :=
    (Finset.measurable_sum _ fun σ _ => hG'.comp (measurable_liftAll σ)).mul measurable_gnomDensPi
  rw [← (measurePreserving_JB (d := d) (s := s) (N := N) q).lintegral_comp_emb
    (JB d s N q).measurableEmbedding]
  set r : ℝ := Real.sqrt β / s with hr
  have hr0 : 0 < r := div_pos hsβ hs
  set K : EuclideanSpace ℝ (FreeIdxB d s N q) → ℝ≥0∞ := fun x =>
    (∑ σ : BL d s N q → Bool, G' (liftAll σ (vY β q x))) * gnomDensPi (vY β q x) with hKdef
  have hK : Measurable K := hH.comp (measurable_vY β q)
  have hJ : ∀ y : EuclideanSpace ℝ (FreeIdxB d s N q), JB d s N q y = vY β q (r • y) := by
    intro y
    simp only [vY, smul_smul, hr]
    rw [div_mul_div_comm, mul_comm (s : ℝ), div_self (by positivity), one_smul]
  have hJK : ∀ y : EuclideanSpace ℝ (FreeIdxB d s N q),
      (∑ σ : BL d s N q → Bool, G' (liftAll σ (JB d s N q y))) * gnomDensPi (JB d s N q y) = K (r • y) :=
    fun y => by rw [hJ y]
  simp_rw [hJK]
  have hcK : Measurable fun a => ENNReal.ofReal |(r ^ Fintype.card (FreeIdxB d s N q))⁻¹| * K a :=
    measurable_const.mul hK
  rw [lintegral_smul_euclid hr0.ne' K hK, ← lintegral_const_mul _ hK,
    ← lintegral_const_mul _ hcK]
  refine lintegral_congr fun x => ?_
  have hjac : ENNReal.ofReal |(r ^ Fintype.card (FreeIdxB d s N q))⁻¹| = ENNReal.ofReal (jacB d s N β q) := by
    congr 1
    rw [abs_of_pos (by positivity), ← inv_pow, hr, inv_div]; rfl
  have hZ : (specZE β q e)⁻¹ = ENNReal.ofReal (specZE β q e).toReal⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (specZE_toReal_pos β q e), ENNReal.ofReal_toReal (specZE_ne β q e).2]
  have hG'x : ∀ σ, G' (liftAll σ (vY β q x)) =
      ENNReal.ofReal (Real.exp (-(β * wilsonDev (merge q (liftAll σ (vY β q x)) e)))) * F x := by
    intro σ
    simp only [hG'def, boltz]
    rw [locChart_lift hβ]
  simp only [hKdef, hG'x, hjac, hZ, ← Finset.sum_mul, gnomDensPi]
  have hsplit : ∀ a b c e : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      ENNReal.ofReal (a * b * c * e) =
        ENNReal.ofReal a * ENNReal.ofReal b * ENNReal.ofReal c * ENNReal.ofReal e := by
    intro a b c e ha hb hc
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul ha]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ => (Real.exp_pos _).le),
    ← ENNReal.ofReal_prod_of_nonneg (fun c _ => (gnomDens_pos _).le), mLocE,
    hsplit _ _ _ _ (inv_nonneg.mpr (specZE_toReal_pos β q e).le) (by unfold jacB; positivity)
      (Finset.sum_nonneg fun σ _ => (Real.exp_pos _).le)]
  ring

theorem locLawE_eq {β : ℝ} (hβ : 0 < β) (q : Block d N) (e : EL d s N q → SU2) :
    locLawE β q e = volume.withDensity fun y => ENNReal.ofReal (mLocE β q e y) := by
  ext T hT
  rw [← lintegral_indicator_one hT, lintegral_locLawE hβ q e _ (measurable_one.indicator hT),
    withDensity_apply _ hT, ← lintegral_indicator hT]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ T
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; simp
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; simp

/-! ### The shifted reference Gaussian `N(m(e), K_q⁻¹)` -/

/-- **The shifted local Gaussian** `N(m(e), K_q⁻¹)` (Mathlib's `multivariateGaussian`). -/
noncomputable def gaussE (β : ℝ) (q : Block d N) (e : EL d s N q → SU2) :
    Measure (EuclideanSpace ℝ (FreeIdxB d s N q)) :=
  multivariateGaussian (WithLp.toLp 2 (mE β q e)) (Kq d s N q)⁻¹

instance (β : ℝ) (q : Block d N) (e : EL d s N q → SU2) : IsProbabilityMeasure (gaussE β q e) := by
  unfold gaussE; infer_instance

theorem multivariateGaussian_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    multivariateGaussian μ S = (multivariateGaussian 0 S).map (fun z => μ + z) := by
  unfold multivariateGaussian
  rw [Measure.map_map (measurable_const_add μ) (by fun_prop)]
  congr 1
  funext x; simp [Function.comp]

theorem withDensity_map_add {ι : Type*} [Fintype ι] (c : EuclideanSpace ℝ ι)
    (g : EuclideanSpace ℝ ι → ℝ≥0∞) (hg : Measurable g) :
    (volume.withDensity g).map (fun z => c + z) = volume.withDensity fun z => g (z - c) := by
  have hτ : Measurable fun z : EuclideanSpace ℝ ι => c + z := (continuous_const.add continuous_id).measurable
  ext T hT
  rw [Measure.map_apply hτ hT, withDensity_apply _ (hτ hT), withDensity_apply _ hT,
    ← lintegral_indicator (hτ hT), ← lintegral_indicator hT]
  have hf : Measurable fun z : EuclideanSpace ℝ ι => T.indicator (fun z => g (z - c)) z :=
    (hg.comp (measurable_id.sub_const c)).indicator hT
  conv_rhs => rw [← lintegral_add_left_eq_self _ c]
  refine lintegral_congr fun y => ?_
  by_cases hy : c + y ∈ T
  · rw [Set.indicator_of_mem (show y ∈ (fun z => c + z) ⁻¹' T from hy), Set.indicator_of_mem hy]
    simp
  · rw [Set.indicator_of_notMem (show y ∉ (fun z => c + z) ⁻¹' T from hy), Set.indicator_of_notMem hy]

theorem gaussE_eq_map (β : ℝ) (q : Block d N) (e : EL d s N q → SU2) :
    gaussE β q e = (gaussB d s N q).map (fun z => WithLp.toLp 2 (mE β q e) + z) := by
  rw [gaussE, gaussB, multivariateGaussian_shift]

theorem gaussE_eq_withDensity (β : ℝ) (q : Block d N) (e : EL d s N q → SU2) :
    gaussE β q e = volume.withDensity fun y =>
      ENNReal.ofReal (gaussPDFMat ((Kq d s N q)⁻¹) (y - WithLp.toLp 2 (mE β q e))) := by
  rw [gaussE_eq_map, gaussB, multivariateGaussian_eq_withDensity (Kq_inv_posDef q)]
  exact withDensity_map_add _ (fun y => ENNReal.ofReal (gaussPDFMat ((Kq d s N q)⁻¹) y))
    (ENNReal.measurable_ofReal.comp (measurable_gaussPDFMat _))

/-- The exact density of the exterior chart law w.r.t. the shifted Gaussian. -/
noncomputable def wE (β : ℝ) (q : Block d N) (e : EL d s N q → SU2)
    (y : EuclideanSpace ℝ (FreeIdxB d s N q)) : ℝ :=
  mLocE β q e y / gaussPDFMat ((Kq d s N q)⁻¹) (y - WithLp.toLp 2 (mE β q e))

theorem measurable_wE (β : ℝ) (q : Block d N) (e : EL d s N q → SU2) : Measurable (wE β q e) :=
  (measurable_mLocE β q e).div ((measurable_gaussPDFMat _).comp (measurable_id.sub_const _))

theorem wE_nonneg (β : ℝ) (q : Block d N) (e : EL d s N q → SU2) (y) : 0 ≤ wE β q e y :=
  div_nonneg (mLocE_nonneg β q e y) (gaussPDFMat_pos _ (Kq_inv_posDef q) _).le

/-- **The `density` field:** the exterior chart law is the shifted Gaussian with density `wE`. -/
theorem locLawE_density {β : ℝ} (hβ : 0 < β) (q : Block d N) (e : EL d s N q → SU2) :
    locLawE β q e = (gaussE β q e).withDensity fun y => ENNReal.ofReal (wE β q e y) := by
  have hw : Measurable fun y => ENNReal.ofReal (wE β q e y) :=
    ENNReal.measurable_ofReal.comp (measurable_wE β q e)
  have hg : Measurable fun y : EuclideanSpace ℝ (FreeIdxB d s N q) =>
      ENNReal.ofReal (gaussPDFMat ((Kq d s N q)⁻¹) (y - WithLp.toLp 2 (mE β q e))) :=
    ENNReal.measurable_ofReal.comp ((measurable_gaussPDFMat _).comp (measurable_id.sub_const _))
  rw [locLawE_eq hβ, gaussE_eq_withDensity, ← withDensity_mul _ hg hw]
  congr 1
  funext y
  simp only [Pi.mul_apply, wE]
  rw [← ENNReal.ofReal_mul (gaussPDFMat_pos _ (Kq_inv_posDef q) _).le,
    mul_div_cancel₀ _ (gaussPDFMat_pos _ (Kq_inv_posDef q) _).ne']

/-- **The exterior log-density remainder**
`V_e(y) = β(S(y,e) − S(0,e)) − (½⟨y−m,K_q(y−m)⟩ − ½⟨m,K_q m⟩) + haar(y) − log fold_e(y)`. -/
noncomputable def VE (β : ℝ) (q : Block d N) (e : EL d s N q → SU2)
    (y : EuclideanSpace ℝ (FreeIdxB d s N q)) : ℝ :=
  β * (SE β q e y - SE β q e 0) -
    ((1 / 2) * ((y.ofLp - mE β q e) ⬝ᵥ (Kq d s N q *ᵥ (y.ofLp - mE β q e))) -
      (1 / 2) * (mE β q e ⬝ᵥ (Kq d s N q *ᵥ mE β q e))) +
    haarLoc β q y - Real.log (foldE β q e y)

/-- **The exterior block constant** `r(e) = Z_q(e)⁻¹ jac (2π²)^{−|q|} c_{K_q}⁻¹ e^{−βS(0,e) + ½⟨m,K_q m⟩}`. -/
noncomputable def rE (β : ℝ) (q : Block d N) (e : EL d s N q → SU2) : ℝ :=
  (specZE β q e).toReal⁻¹ * jacB d s N β q *
    ((2 * Real.pi ^ 2)⁻¹) ^ Fintype.card (BL d s N q) / gaussConstB d s N q *
    Real.exp (-(β * SE β q e 0) + (1 / 2) * (mE β q e ⬝ᵥ (Kq d s N q *ᵥ mE β q e)))

/-- **`w_e = r(e) e^{−V_e}` everywhere.** -/
theorem wE_eq (β : ℝ) (q : Block d N) (e : EL d s N q → SU2) (y : EuclideanSpace ℝ (FreeIdxB d s N q)) :
    wE β q e y = rE β q e * Real.exp (-VE β q e y) := by
  have hZ := specZE_toReal_pos β q e
  have hF := foldE_pos β q e y
  have hg := gaussConstB_pos (d := d) (s := s) (N := N) q
  have hsum : ∑ σ : BL d s N q → Bool,
      Real.exp (-(β * wilsonDev (merge q (liftAll σ (vY β q y)) e))) =
      Real.exp (-(β * SE β q e y)) * foldE β q e y := by
    rw [foldE, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Real.exp_add]; congr 1; ring
  have hprod : ∏ c, gnomDens (vY β q y c) =
      ((2 * Real.pi ^ 2)⁻¹) ^ Fintype.card (BL d s N q) * Real.exp (-haarLoc β q y) := by
    have hterm : ∀ c : BL d s N q, gnomDens (vY β q y c) =
        (2 * Real.pi ^ 2)⁻¹ * Real.exp (-(2 * Real.log (1 + ∑ α, vY β q y c α ^ 2))) := by
      intro c
      have hpos : 0 < 1 + ∑ α, vY β q y c α ^ 2 :=
        add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [gnomDens, show -(2 * Real.log (1 + ∑ α, vY β q y c α ^ 2)) =
        -(Real.log ((1 + ∑ α, vY β q y c α ^ 2) ^ 2)) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_neg, Real.exp_log (pow_pos hpos 2)]
    rw [Finset.prod_congr rfl fun c _ => hterm c, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, haarLoc, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  have hgauss : gaussPDFMat ((Kq d s N q)⁻¹) (y - WithLp.toLp 2 (mE β q e)) =
      gaussConstB d s N q * Real.exp (-(1 / 2) *
        ((y.ofLp - mE β q e) ⬝ᵥ (Kq d s N q *ᵥ (y.ofLp - mE β q e)))) := by
    rw [gaussPDFMat, Kq_inv_inv, gaussConstB]; rfl
  rw [wE, mLocE, hsum, hprod, hgauss, rE, VE]
  set Q := (y.ofLp - mE β q e) ⬝ᵥ (Kq d s N q *ᵥ (y.ofLp - mE β q e))
  set Qm := mE β q e ⬝ᵥ (Kq d s N q *ᵥ mE β q e)
  set S1 := SE β q e y
  set S0 := SE β q e 0
  set H := haarLoc β q y
  set Fo := foldE β q e y
  have hG : gaussConstB d s N q ≠ 0 := hg.ne'
  have he : Real.exp (-(1 / 2) * Q) ≠ 0 := (Real.exp_pos _).ne'
  have hq : Real.exp (-(1 / 2) * Q) * Real.exp ((1 / 2) * Q) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  have k1 : Real.exp (-(β * S0) + (1 / 2) * Qm) *
      Real.exp (-(β * (S1 - S0) - ((1 / 2) * Q - (1 / 2) * Qm) + H - Real.log Fo)) =
      Real.exp (-(β * S1)) * Fo * Real.exp (-H) * Real.exp ((1 / 2) * Q) := by
    have : (-(β * S0) + (1 / 2) * Qm) + -(β * (S1 - S0) - ((1 / 2) * Q - (1 / 2) * Qm) + H -
        Real.log Fo) = -(β * S1) + -H + (1 / 2) * Q + Real.log Fo := by ring
    rw [← Real.exp_add, this, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hF]; ring
  rw [mul_assoc _ (Real.exp _) (Real.exp _), k1, div_eq_iff (mul_ne_zero hG he)]
  have : (specZE β q e).toReal⁻¹ * jacB d s N β q * ((2 * Real.pi ^ 2)⁻¹) ^ Fintype.card (BL d s N q) /
      gaussConstB d s N q * (Real.exp (-(β * S1)) * Fo * Real.exp (-H) * Real.exp ((1 / 2) * Q)) *
      (gaussConstB d s N q * Real.exp (-(1 / 2) * Q)) =
      (specZE β q e).toReal⁻¹ * jacB d s N β q * ((2 * Real.pi ^ 2)⁻¹) ^ Fintype.card (BL d s N q) *
      Real.exp (-(β * S1)) * Fo * Real.exp (-H) *
      (Real.exp (-(1 / 2) * Q) * Real.exp ((1 / 2) * Q)) *
      (gaussConstB d s N q / gaussConstB d s N q) := by ring
  rw [this, hq, div_self hG]; ring

/-! ## Part E. Large field with a small-field exterior: local action, regularity, normaliser -/

/-- A plaquette touches the block. -/
def Tch (q : Block d N) (x : Site d s N) (μ ν : Fin d) : Prop := ∃ k, linkPos x μ ν k ∈ Bset d s N q

noncomputable instance (q : Block d N) (x : Site d s N) (μ ν : Fin d) : Decidable (Tch q x μ ν) :=
  Classical.propDecidable _

/-- Wilson action of the plaquettes touching the block. -/
noncomputable def Tloc (q : Block d N) (W : Link d s N → SU2) : ℝ :=
  ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d,
    if Tch q x μ ν then (if μ < ν then 1 - SU2.halfTr (plaqT W x μ ν) else 0) else 0

/-- Wilson action of the plaquettes not touching the block. -/
noncomputable def Ffar (q : Block d N) (W : Link d s N → SU2) : ℝ :=
  ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d,
    if Tch q x μ ν then 0 else (if μ < ν then 1 - SU2.halfTr (plaqT W x μ ν) else 0)

theorem wilsonDev_split (q : Block d N) (W : Link d s N → SU2) :
    wilsonDev W = Tloc q W + Ffar q W := by
  simp only [wilsonDev, Tloc, Ffar, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ =>
    Finset.sum_congr rfl fun ν _ => ?_
  split_ifs <;> simp

theorem Tloc_nonneg (q : Block d N) (W : Link d s N → SU2) : 0 ≤ Tloc q W :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => by
    by_cases h : Tch q x μ ν
    · rw [if_pos h]; exact (wilsonDev_term_bounds W x μ ν).1
    · rw [if_neg h]

theorem Ffar_merge (q : Block d N) (a a' : BL d s N q → SU2) (e : EL d s N q → SU2) :
    Ffar q (merge q a e) = Ffar q (merge q a' e) := by
  unfold Ffar
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ =>
    Finset.sum_congr rfl fun ν _ => ?_
  by_cases h : Tch q x μ ν
  · simp [h]
  · have hx : ∀ k, linkPos x μ ν k ∉ Bset d s N q := fun k hk => h ⟨k, hk⟩
    simp only [h, if_false, plaqT_congr (merge q a e) (merge q a' e) x μ ν
      (fun k => merge_off q a a' e _ (hx k))]

omit [NeZero s] [NeZero N] in
theorem linkPos_swap (x : Site d s N) (μ ν : Fin d) (k : Fin 4) :
    linkPos x ν μ k = linkPos x μ ν (Fin.rev k) := by
  fin_cases k <;> simp [linkPos, plaqPos]

theorem Tch_swap (q : Block d N) (x : Site d s N) (μ ν : Fin d) : Tch q x ν μ → Tch q x μ ν := by
  rintro ⟨k, hk⟩
  exact ⟨Fin.rev k, by rwa [← linkPos_swap]⟩

theorem halfTr_le_Tloc (q : Block d N) (W : Link d s N → SU2) (x : Site d s N) (κ μ : Fin d)
    (h : Tch q x κ μ) : 1 - SU2.halfTr (plaqT W x κ μ) ≤ Tloc q W := by
  have hterm : ∀ μ ν : Fin d, μ < ν → Tch q x μ ν →
      1 - SU2.halfTr (plaqT W x μ ν) ≤ Tloc q W := by
    intro μ ν hμν hT
    set g : Site d s N → Fin d → Fin d → ℝ := fun x μ ν =>
      if Tch q x μ ν then (if μ < ν then 1 - SU2.halfTr (plaqT W x μ ν) else 0) else 0 with hg
    have hg0 : ∀ x μ ν, 0 ≤ g x μ ν := fun x μ ν => by
      simp only [hg]
      by_cases h : Tch q x μ ν
      · rw [if_pos h]; exact (wilsonDev_term_bounds W x μ ν).1
      · rw [if_neg h]
    have h1 : g x μ ν ≤ ∑ ν' : Fin d, g x μ ν' :=
      Finset.single_le_sum (f := fun ν' => g x μ ν') (fun _ _ => hg0 _ _ _) (Finset.mem_univ ν)
    have h2 : ∑ ν' : Fin d, g x μ ν' ≤ ∑ μ' : Fin d, ∑ ν' : Fin d, g x μ' ν' :=
      Finset.single_le_sum (f := fun μ' => ∑ ν' : Fin d, g x μ' ν')
        (fun _ _ => Finset.sum_nonneg fun _ _ => hg0 _ _ _) (Finset.mem_univ μ)
    have h3 : ∑ μ' : Fin d, ∑ ν' : Fin d, g x μ' ν' ≤ ∑ x', ∑ μ' : Fin d, ∑ ν' : Fin d, g x' μ' ν' :=
      Finset.single_le_sum (f := fun x' => ∑ μ' : Fin d, ∑ ν' : Fin d, g x' μ' ν')
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hg0 _ _ _)
        (Finset.mem_univ x)
    have hx : g x μ ν = 1 - SU2.halfTr (plaqT W x μ ν) := by simp [hg, hT, hμν]
    have : Tloc q W = ∑ x', ∑ μ' : Fin d, ∑ ν' : Fin d, g x' μ' ν' := rfl
    linarith
  rcases lt_trichotomy κ μ with hlt | heq | hgt
  · exact hterm κ μ hlt h
  · subst heq
    have : plaqT W x κ κ = SU2.one := by
      simp only [plaqT, BalabanStage4Regularity.mul_def, BalabanStage4Regularity.inv_def,
        BalabanStage4Regularity.one_def]; group
    rw [this]; simpa [SU2.halfTr, SU2.one] using Tloc_nonneg q W
  · have hinv : plaqT W x κ μ = SU2.inv (plaqT W x μ κ) := by
      simp only [plaqT, BalabanStage4Regularity.mul_def, BalabanStage4Regularity.inv_def]; group
    rw [hinv]
    have : SU2.halfTr (SU2.inv (plaqT W x μ κ)) = SU2.halfTr (plaqT W x μ κ) := by
      simp [SU2.halfTr, SU2.inv]
    rw [this]; exact hterm μ κ hgt (Tch_swap q x μ κ h)

/-- Links off the block, under `merge`, are exterior links or `1`. -/
theorem qd_merge_off (q : Block d N) (a : BL d s N q → SU2) (e : EL d s N q → SU2) {ε : ℝ}
    (hε : 0 ≤ ε) (he : ∀ c, qd (e c) SU2.one ≤ ε) (ℓ : Link d s N) (hℓ : ℓ ∉ Bset d s N q) :
    qd (merge q a e ℓ) SU2.one ≤ ε := by
  simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
  by_cases hf : IsFree ℓ
  · have hb : ¬ blk ℓ.1 = q := fun hb => hℓ ⟨hf, hb⟩
    rw [merge, freeCfg_free _ hf]
    simp only [eSplitB, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_neg hb]
    exact he _
  · rw [merge, freeCfg_nonfree _ hf, ← BalabanStage4Regularity.one_def, qd_self]; exact hε

theorem qd_le_sqrt_halfTr (U : SU2) : qd U SU2.one ≤ Real.sqrt (2 * (1 - SU2.halfTr U)) := by
  rw [qd_one_eq]; refine le_of_eq ?_; congr 1

/-- **Nonlinear regularity with a small-field exterior.**  If every exterior link is within `ε`
of `1`, every link of `W = a ∪ e` obeys `‖W_ℓ − 1‖ ≤ regConst · (√(2 T_q(W)) + 4ε)`, where
`T_q` is the action of the plaquettes touching the block. -/
theorem qd_link_le_Tloc (q : Block d N) (a : BL d s N q → SU2) (e : EL d s N q → SU2) {ε : ℝ}
    (hε : 0 ≤ ε) (he : ∀ c, qd (e c) SU2.one ≤ ε) (ℓ : Link d s N) :
    qd (merge q a e ℓ) SU2.one ≤
      regConst d s * (Real.sqrt (2 * Tloc q (merge q a e)) + 4 * ε) := by
  set W := merge q a e with hW
  have hT : ∀ ℓ, IsTree ℓ → W ℓ = 1 := freeCfg_tree _
  have hA : ∀ qμ, W (axLink qμ) = 1 := freeCfg_ax _
  have hP : ∀ x κ μ, qd (plaqT W x κ μ) SU2.one ≤ Real.sqrt (2 * Tloc q W) + 4 * ε := by
    intro x κ μ
    by_cases h : Tch q x κ μ
    · refine (qd_le_sqrt_halfTr _).trans ?_
      have := halfTr_le_Tloc q W x κ μ h
      have : Real.sqrt (2 * (1 - SU2.halfTr (plaqT W x κ μ))) ≤ Real.sqrt (2 * Tloc q W) :=
        Real.sqrt_le_sqrt (by linarith)
      linarith
    · have hx : ∀ k, linkPos x κ μ k ∉ Bset d s N q := fun k hk => h ⟨k, hk⟩
      have h0 := qd_merge_off q a e hε he _ (hx 0)
      have h1 := qd_merge_off q a e hε he _ (hx 1)
      have h2 := qd_merge_off q a e hε he _ (hx 2)
      have h3 := qd_merge_off q a e hε he _ (hx 3)
      simp only [linkPos, plaqPos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2 h3
      have := qd_plaqT_le_sum W x κ μ
      have := Real.sqrt_nonneg (2 * Tloc q W)
      linarith
  have hV : ∀ (q' : Block d N) (μ : Fin d), qd (coarseLink W q' μ) SU2.one ≤ 0 := by
    intro q' μ
    have := congrFun (coarseV_of_tree W hT) (q', μ)
    simp only [coarseV] at this
    rw [this, hA]; exact (qd_self _).le
  have h := balaban_regularity W (by positivity) le_rfl hP hV ℓ
  rw [gaugeFix_of_tree W hT, zero_add] at h
  exact h

/-- On `G_p(q)` every exterior link is within `ε = √(6 s²p²/β)` of `1`. -/
theorem qd_ext_le {β p : ℝ} (hβ : 0 < β) (q : Block d N) {e : EL d s N q → SU2}
    (he : e ∈ ExtSmall β p q) (c : EL d s N q) :
    qd (e c) SU2.one ≤ Real.sqrt (6 * ((s : ℝ) ^ 2 * p ^ 2 / β)) := by
  obtain ⟨ha0, hc⟩ := he c
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have hsβ := Real.sqrt_pos.mpr hβ
  set u := e c
  have hn := u.norm_sq
  have ha1 : u.a0 ≤ 1 := by nlinarith [sq_nonneg u.a1, sq_nonneg u.a2, sq_nonneg u.a3]
  have hcomp : ∀ x : ℝ, |Real.sqrt β / s * (x / u.a0)| ≤ p → x ^ 2 ≤ (s : ℝ) ^ 2 * p ^ 2 / β := by
    intro x hx
    have e1 : |Real.sqrt β / s * (x / u.a0)| = Real.sqrt β * |x| / (s * u.a0) := by
      rw [abs_mul, abs_div, abs_div, abs_of_pos hsβ, abs_of_pos hs, abs_of_pos ha0]; ring
    rw [e1, div_le_iff₀ (by positivity)] at hx
    have hx2 : (Real.sqrt β * |x|) ^ 2 ≤ (p * (s * u.a0)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hx 2
    rw [mul_pow, Real.sq_sqrt hβ.le, sq_abs] at hx2
    rw [le_div_iff₀ hβ]
    have : (p * (s * u.a0)) ^ 2 ≤ (s : ℝ) ^ 2 * p ^ 2 := by
      have : u.a0 ^ 2 ≤ 1 := by nlinarith
      have e2 : (p * (s * u.a0)) ^ 2 = (s : ℝ) ^ 2 * p ^ 2 * u.a0 ^ 2 := by ring
      rw [e2]; nlinarith [sq_nonneg ((s : ℝ) * p)]
    nlinarith
  have k1 := hcomp u.a1 (by simpa [chartInv] using hc 0)
  have k2 := hcomp u.a2 (by simpa [chartInv] using hc 1)
  have k3 := hcomp u.a3 (by simpa [chartInv] using hc 2)
  rw [qd_one_eq]
  refine Real.sqrt_le_sqrt ?_
  simp only [chord]
  nlinarith

/-- A block link in the closed lower hemisphere, or with a chart coordinate above `P`, is at
squared chordal distance `≥ s²P²/(2β)` from `1` (for `s²P² ≤ β`). -/
theorem qd_sq_ge_of_bad {β P : ℝ} (hβ : 0 < β) (hP : 0 ≤ P) (hPβ : (s : ℝ) ^ 2 * P ^ 2 ≤ β)
    (u : SU2) (hbad : u.a0 ≤ 0 ∨ ∃ α, P < |Real.sqrt β / s * chartInv u α|) :
    (s : ℝ) ^ 2 * P ^ 2 / (2 * β) ≤ qd u SU2.one ^ 2 := by
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  rw [qd_one_sq]; simp only [chord]
  have hT1 : (s : ℝ) ^ 2 * P ^ 2 / (2 * β) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  rcases hbad with h0 | ⟨α, hi⟩
  · linarith
  · by_cases ha0 : u.a0 ≤ 0
    · linarith
    push Not at ha0
    obtain ⟨c, hc, hn⟩ := chartInv_comp u α
    rw [hc] at hi
    have hi' : P * (s * u.a0) < Real.sqrt β * |c| := by
      have e : |Real.sqrt β / s * (c / u.a0)| = Real.sqrt β * |c| / (s * u.a0) := by
        rw [abs_mul, abs_div, abs_div, abs_of_pos hsβ, abs_of_pos hs, abs_of_pos ha0]; ring
      rw [e, lt_div_iff₀ (by positivity)] at hi
      exact hi
    have hsq : (P * (s * u.a0)) ^ 2 < (Real.sqrt β * |c|) ^ 2 :=
      pow_lt_pow_left₀ hi' (by positivity) (by norm_num)
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hβ.le, sq_abs] at hsq
    set T := (s : ℝ) ^ 2 * P ^ 2 / β with hTdef
    have hT0 : 0 ≤ T := by positivity
    have hT1' : T ≤ 1 := by rw [hTdef, div_le_one hβ]; exact hPβ
    have hTc : T * u.a0 ^ 2 < c ^ 2 := by
      rw [hTdef, div_mul_eq_mul_div, div_lt_iff₀ hβ]; nlinarith
    have hch := chord_ge_of_ratio ha0 hn hT0 hT1' hTc
    have e2 : (s : ℝ) ^ 2 * P ^ 2 / (2 * β) = T / 2 := by rw [hTdef]; field_simp
    rw [e2]; linarith

/-- **Large block field costs local action, uniformly over small-field exteriors.**  For
`e ∈ G_p(q)`, `768 regConst² p² ≤ P²` and `s²P² ≤ β`: a block link in the lower hemisphere or with
a chart coordinate above `P` forces `T_q(a ∪ e) ≥ s²P²/(16 regConst² β)`. -/
theorem Tloc_ge_of_bad (hs : 2 ≤ s) (hd : 2 ≤ d) {β p P : ℝ} (hβ : 0 < β)
    (hPp : 768 * (regConst d s : ℝ) ^ 2 * p ^ 2 ≤ P ^ 2) (hP : 0 ≤ P)
    (hPβ : (s : ℝ) ^ 2 * P ^ 2 ≤ β) (q : Block d N) {e : EL d s N q → SU2}
    (he : e ∈ ExtSmall β p q) (a : BL d s N q → SU2) (c : BL d s N q)
    (hbad : (a c).a0 ≤ 0 ∨ ∃ α, P < |Real.sqrt β / s * chartInv (a c) α|) :
    (s : ℝ) ^ 2 * P ^ 2 / (16 * (regConst d s : ℝ) ^ 2 * β) ≤ Tloc q (merge q a e) := by
  have hR := regConst_pos hs hd
  set R := (regConst d s : ℝ)
  set ε := Real.sqrt (6 * ((s : ℝ) ^ 2 * p ^ 2 / β)) with hεdef
  have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
  have hε2 : ε ^ 2 = 6 * ((s : ℝ) ^ 2 * p ^ 2 / β) := Real.sq_sqrt (by positivity)
  set T := Tloc q (merge q a e)
  have hT0 : 0 ≤ T := Tloc_nonneg q _
  set u := Real.sqrt (2 * T) with hudef
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = 2 * T := Real.sq_sqrt (by linarith)
  set X := qd (a c) SU2.one
  have hX0 : 0 ≤ X := qd_nonneg _ _
  have hreg : X ≤ R * (u + 4 * ε) := by
    have h := qd_link_le_Tloc q a e hε0 (qd_ext_le hβ q he) c.1.1.1
    rwa [merge_block] at h
  set A := (s : ℝ) ^ 2 * P ^ 2 / (2 * β) with hAdef
  have hA0 : 0 ≤ A := by positivity
  have hXA : A ≤ X ^ 2 := qd_sq_ge_of_bad hβ hP hPβ (a c) hbad
  set r := Real.sqrt A
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = A := Real.sq_sqrt hA0
  have hXr : r ≤ X := by
    rw [show X = Real.sqrt (X ^ 2) by rw [Real.sqrt_sq hX0]]; exact Real.sqrt_le_sqrt hXA
  -- `4Rε ≤ r/2`
  have h16 : (4 * R * ε) ^ 2 ≤ (r / 2) ^ 2 := by
    have e1 : (4 * R * ε) ^ 2 = 96 * R ^ 2 * ((s : ℝ) ^ 2 * p ^ 2) / β := by
      rw [show (4 * R * ε) ^ 2 = 16 * R ^ 2 * ε ^ 2 by ring, hε2]; ring
    have e2 : (r / 2) ^ 2 = (s : ℝ) ^ 2 * P ^ 2 / (8 * β) := by
      rw [div_pow, hr2, hAdef]; field_simp; ring
    rw [e1, e2, div_le_div_iff₀ hβ (by positivity)]
    have hsb : 0 ≤ (s : ℝ) ^ 2 * β := by positivity
    have := mul_le_mul_of_nonneg_left hPp hsb
    nlinarith
  have h4 : 4 * R * ε ≤ r / 2 :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp h16
  have hRu : r / 2 ≤ R * u := by nlinarith
  have hRu2 : (r / 2) ^ 2 ≤ (R * u) ^ 2 := pow_le_pow_left₀ (by positivity) hRu 2
  rw [div_pow, hr2, mul_pow, hu2] at hRu2
  rw [div_le_iff₀ (by positivity)]
  have : (s : ℝ) ^ 2 * P ^ 2 = 2 * β * A := by rw [hAdef]; field_simp
  rw [this]
  nlinarith

/-- Every link of `a ∪ e` with `a` in the block ball of radius `δ` and `e` within `ε` of `1`. -/
theorem qd_merge_le (q : Block d N) {a : BL d s N q → SU2} {e : EL d s N q → SU2} {δ ε : ℝ}
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (ha : ∀ c, qd (a c) SU2.one ≤ δ) (he : ∀ c, qd (e c) SU2.one ≤ ε)
    (ℓ : Link d s N) : qd (merge q a e ℓ) SU2.one ≤ δ + ε := by
  by_cases h : ℓ ∈ Bset d s N q
  · simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and] at h
    have := merge_block q a e ⟨⟨⟨ℓ, h.1.1⟩, h.1.2⟩, h.2⟩
    simp only at this
    rw [this]; linarith [ha ⟨⟨⟨ℓ, h.1.1⟩, h.1.2⟩, h.2⟩]
  · linarith [qd_merge_off q a e hε he ℓ h]

open MathIR.YM.BalabanSmallFieldHaarBallVolume in
/-- **STEP 4/5 (normaliser with the exterior near `1`).**  With exterior links within `ε` of `1`:
`Z_q(e) ≥ e^{−β F_far(e)} e^{−8β(δ+ε)²·4d|q|} (⌈4/δ⌉+1)^{−4|q|}`; the far factor `e^{−βF_far(e)}`
is common to every comparison and cancels. -/
theorem specZE_ge {β δ ε : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) (hε : 0 ≤ ε) (q : Block d N)
    {e : EL d s N q → SU2} (he : ∀ c, qd (e c) SU2.one ≤ ε) :
    Real.exp (-(β * Ffar q (merge q (fun _ => 1) e))) *
      Real.exp (-(β * (8 * (δ + ε) ^ 2 * (4 * d * Fintype.card (BL d s N q))))) *
        (1 / ((Nat.ceil (4 / δ) + 1 : ℝ) ^ 4)) ^ Fintype.card (BL d s N q) ≤
      (specZE β q e).toReal := by
  set F0 := Ffar q (merge q (fun _ => 1) e)
  set B := 8 * (δ + ε) ^ 2 * (4 * d * (Fintype.card (BL d s N q) : ℝ)) with hB
  have hball := prodHaar_configBall_ge (BL d s N q) hδ
  have hpt : ∀ c ∈ configBall (BL d s N q) δ,
      ENNReal.ofReal (Real.exp (-(β * F0)) * Real.exp (-(β * B))) ≤ boltz β (merge q c e) := by
    intro c hc
    set W := merge q c e with hWdef
    have hcδ : ∀ c', qd (c c') SU2.one ≤ δ := by
      intro c'
      have := (mem_configBall_iff δ c).mp hc c'
      rw [mem_su2Ball_iff, su2DistSq_one_eq] at this
      exact (pow_le_pow_iff_left₀ (qd_nonneg _ _) hδ.le (by norm_num)).mp this
    have hlink : ∀ ℓ, qd (W ℓ) SU2.one ≤ δ + ε := qd_merge_le q hδ.le hε hcδ he
    have hT : Tloc q W ≤ B := by
      unfold Tloc
      have h := sum_touch_le (Bset d s N q)
        (fun x μ ν => if Tch q x μ ν then (if μ < ν then 1 - SU2.halfTr (plaqT W x μ ν) else 0) else 0)
        (M := 8 * (δ + ε) ^ 2) (by positivity) (fun x μ ν => by
          split_ifs
          · have hq := qd_plaqT_le_sum W x μ ν
            have h4 : qd (plaqT W x μ ν) SU2.one ≤ 4 * (δ + ε) := by
              linarith [hlink (x, μ), hlink (x + unitVec μ, ν), hlink (x + unitVec ν, μ),
                hlink (x, ν)]
            have h16 := pow_le_pow_left₀ (qd_nonneg _ _) h4 2
            rw [qd_one_sq] at h16
            simp only [chord] at h16; simp only [SU2.halfTr]; nlinarith
          · positivity
          · positivity) (fun x μ ν hk => by
          have : ¬ Tch q x μ ν := fun ⟨k, hk'⟩ => hk k hk'
          simp [this])
      rw [card_Bset] at h
      exact h
    have hF : Ffar q W = F0 := Ffar_merge q c (fun _ => 1) e
    rw [boltz, wilsonDev_split q W, hF, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
  have hZ := specZE_ne β q e
  have hmeas := measurableSet_configBall (BL d s N q) δ
  have hle : ENNReal.ofReal (Real.exp (-(β * F0)) * Real.exp (-(β * B))) *
      prodHaar (BL d s N q) (configBall (BL d s N q) δ) ≤ specZE β q e := by
    rw [specZE, ← lintegral_indicator_const hmeas]
    refine lintegral_mono fun c => ?_
    by_cases hc : c ∈ configBall (BL d s N q) δ
    · rw [Set.indicator_of_mem hc]; exact hpt c hc
    · rw [Set.indicator_of_notMem hc]; exact zero_le
  have h2 := ENNReal.toReal_mono hZ.2 hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
  refine le_trans ?_ h2
  exact mul_le_mul_of_nonneg_left hball (by positivity)

/-- Mass of an event of large local action under the exterior kernel. -/
theorem specK_le_of_Tloc {β : ℝ} (hβ : 0 ≤ β) (q : Block d N) (e : EL d s N q → SU2)
    {E : Set (BL d s N q → SU2)} (hE : MeasurableSet E) (θ : ℝ)
    (hθ : ∀ a ∈ E, θ ≤ Tloc q (merge q a e)) :
    (specK β q e E).toReal ≤
      Real.exp (-(β * θ)) * Real.exp (-(β * Ffar q (merge q (fun _ => 1) e))) /
        (specZE β q e).toReal := by
  set F0 := Ffar q (merge q (fun _ => 1) e)
  have hZ := specZE_ne β q e
  have h1 : specK β q e E ≤ (specZE β q e)⁻¹ *
      ENNReal.ofReal (Real.exp (-(β * θ)) * Real.exp (-(β * F0))) := by
    rw [← lintegral_indicator_one hE, lintegral_specK β q e _ (measurable_one.indicator hE)]
    refine mul_le_mul_right (le_trans (lintegral_mono (g := fun _ => ENNReal.ofReal
      (Real.exp (-(β * θ)) * Real.exp (-(β * F0)))) fun a => ?_) ?_) _
    · by_cases ha : a ∈ E
      · rw [Set.indicator_of_mem ha, Pi.one_apply, mul_one, boltz, wilsonDev_split q,
          Ffar_merge q a (fun _ => 1) e, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have := hθ a ha
        nlinarith
      · rw [Set.indicator_of_notMem ha, mul_zero]; exact zero_le
    · rw [lintegral_const, measure_univ, mul_one]
  have hne : (specZE β q e)⁻¹ * ENNReal.ofReal (Real.exp (-(β * θ)) * Real.exp (-(β * F0))) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hZ.1) ENNReal.ofReal_ne_top
  refine (ENNReal.toReal_mono hne h1).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity), div_eq_inv_mul]

/-! ## Part F. Explicit constants and the uniform local bridge (Step 6) -/

/-- **The box scale** `A(d,s) = 2 M(d,s) + 128 regConst d s^d`: the block box is `|y_i| ≤ A p`
when the exterior is in `G_p(q)`.  The `2M` part keeps the shifted mean deep inside the box; the
`128 regConst d s^d` part makes the large-field action beat the exterior's own energy. -/
noncomputable def boxScale (d s : ℕ) : ℝ := 2 * meanConst d s + 128 * regConst d s * d * (s : ℝ) ^ d

omit [NeZero s] in
theorem meanConst_nonneg (hs : 2 ≤ s) (hd : 2 ≤ d) : 0 ≤ meanConst d s := by
  have := coercLoc_pos hs hd; unfold meanConst; positivity

omit [NeZero s] in
theorem boxScale_ge (hs : 2 ≤ s) (hd : 2 ≤ d) :
    128 * regConst d s * d * (s : ℝ) ^ d ≤ boxScale d s := by
  have := meanConst_nonneg hs hd; unfold boxScale; linarith

omit [NeZero s] in
theorem one_le_sd (hs : 2 ≤ s) : (1 : ℝ) ≤ (s : ℝ) ^ d :=
  one_le_pow₀ (by exact_mod_cast (show 1 ≤ s by omega))

omit [NeZero s] in
theorem one_le_boxScale (hs : 2 ≤ s) (hd : 2 ≤ d) : 1 ≤ boxScale d s := by
  have hR := regConst_pos hs hd
  have h1 := one_le_sd (d := d) hs
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  refine le_trans ?_ (boxScale_ge hs hd)
  have : (1 : ℝ) ≤ (regConst d s : ℝ) * d := by nlinarith
  nlinarith

/-- **The exterior-uniform block deviation** (box `|y_i| ≤ P`):
`δ_E(β,P) = 2·42·4d·(d s^d)·s³P³/√β + 6(d s^d)·s²P²/β + (d s^d) log(1 + e^{−β/K_f})`. -/
noncomputable def deltaE (d s : ℕ) (β P : ℝ) : ℝ :=
  2 * (42 * ((s : ℝ) ^ 3 * P ^ 3 / Real.sqrt β)) * (4 * d * (d * (s : ℝ) ^ d)) +
    6 * (d * (s : ℝ) ^ d) * ((s : ℝ) ^ 2 * P ^ 2 / β) +
    (d * (s : ℝ) ^ d) * Real.log (1 + Real.exp (-(β / foldConst d s)))

/-- **`|V_e| ≤ δ_E` on the block box, uniformly over `e ∈ G_p(q)`, every `N`, every block.** -/
theorem VE_bound (hs : 2 ≤ s) (hd : 2 ≤ d) {β p P : ℝ} (hβ : 0 < β) (hp : 0 ≤ p) (hpP : p ≤ P)
    (hPβ : 144 * ((s : ℝ) ^ 2 * P ^ 2) ≤ β) (q : Block d N) {e : EL d s N q → SU2}
    (he : e ∈ ExtSmall β p q) {y : EuclideanSpace ℝ (FreeIdxB d s N q)} (hy : ∀ i, |y.ofLp i| ≤ P) :
    |VE β q e y| ≤ deltaE d s β P := by
  have hP : 0 ≤ P := hp.trans hpP
  have h1 := quadE_bound hβ hp hpP hPβ q he hy
  rw [complete_square] at h1
  have h2 := haarLoc_bounds hβ q hy
  obtain ⟨hF1, hF2⟩ := foldE_bounds hs hd hβ hp hpP hPβ q he hy
  have hL0 : 0 ≤ Real.log (foldE β q e y) := Real.log_nonneg hF1
  have hL1 : Real.log (foldE β q e y) ≤
      Fintype.card (BL d s N q) * Real.log (1 + Real.exp (-(β / foldConst d s))) := by
    refine (Real.log_le_log (by linarith) hF2).trans (le_of_eq ?_)
    rw [Real.log_pow]
  have hc := card_BL_le (d := d) (s := s) (N := N) q
  have hE : 0 ≤ (s : ℝ) ^ 3 * P ^ 3 / Real.sqrt β :=
    div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg s) 3) (pow_nonneg hP 3)) (Real.sqrt_nonneg β)
  have hT : 0 ≤ (s : ℝ) ^ 2 * P ^ 2 / β :=
    div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg s) 2) (pow_nonneg hP 2)) hβ.le
  have hl : 0 ≤ Real.log (1 + Real.exp (-(β / foldConst d s))) :=
    Real.log_nonneg (by linarith [Real.exp_pos (-(β / foldConst d s))])
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have k1 : 2 * (42 * ((s : ℝ) ^ 3 * P ^ 3 / Real.sqrt β)) * (4 * d * Fintype.card (BL d s N q)) ≤
      2 * (42 * ((s : ℝ) ^ 3 * P ^ 3 / Real.sqrt β)) * (4 * d * (d * (s : ℝ) ^ d)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by linarith)) (by linarith)
  have k2 : 6 * (Fintype.card (BL d s N q) : ℝ) * ((s : ℝ) ^ 2 * P ^ 2 / β) ≤
      6 * (d * (s : ℝ) ^ d) * ((s : ℝ) ^ 2 * P ^ 2 / β) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) hT
  have k3 : (Fintype.card (BL d s N q) : ℝ) * Real.log (1 + Real.exp (-(β / foldConst d s))) ≤
      (d * (s : ℝ) ^ d) * Real.log (1 + Real.exp (-(β / foldConst d s))) :=
    mul_le_mul_of_nonneg_right hc hl
  have hV : VE β q e y = (β * (SE β q e y - SE β q e 0) -
      ((1 / 2) * ((y.ofLp - mE β q e) ⬝ᵥ (Kq d s N q *ᵥ (y.ofLp - mE β q e))) -
        (1 / 2) * (mE β q e ⬝ᵥ (Kq d s N q *ᵥ mE β q e)))) +
      haarLoc β q y - Real.log (foldE β q e y) := rfl
  rw [hV, deltaE]
  have ha := abs_le.mp h1
  rw [abs_le]
  constructor <;> linarith [ha.1, ha.2, h2.1, h2.2]

/-- **The exterior-uniform large-field mass for the block law**
`ε_μ(β,p) = e^{−s²(A p)²/(16 regConst²) + 32 d (d s^d)(1 + 12 s²p²)} / Z_loc(β)`. -/
noncomputable def epsMuE (d s : ℕ) (β p : ℝ) : ℝ :=
  Real.exp (-((s : ℝ) ^ 2 * (boxScale d s * p) ^ 2 / (16 * (regConst d s : ℝ) ^ 2)) +
    32 * d * (d * (s : ℝ) ^ d) * (1 + 12 * ((s : ℝ) ^ 2 * p ^ 2))) / ZlowLoc d s β

/-- The reference tail `ε_ν(p) = 6 d s^d e^{−c_loc (128 regConst d s^d p)²/2}`. -/
noncomputable def epsNuE (d s : ℕ) (p : ℝ) : ℝ :=
  2 * (3 * (d * (s : ℝ) ^ d)) *
    Real.exp (-((128 * regConst d s * d * (s : ℝ) ^ d * p) ^ 2 * coercLoc d s / 2))

/-- **The exterior-uniform `εL`.** -/
noncomputable def epsE (d s : ℕ) (β p : ℝ) : ℝ := max (epsMuE d s β p) (epsNuE d s p)

/-- **Large block field under the exterior kernel, uniformly over `e ∈ G_p(q)`.** -/
theorem specK_bad_le (hs : 2 ≤ s) (hd : 2 ≤ d) {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p)
    (hPβ : 144 * ((s : ℝ) ^ 2 * (boxScale d s * p) ^ 2) ≤ β) (q : Block d N)
    {e : EL d s N q → SU2} (he : e ∈ ExtSmall β p q) {E : Set (BL d s N q → SU2)}
    (hE : MeasurableSet E)
    (hbad : ∀ a ∈ E, ∃ c, (a c).a0 ≤ 0 ∨ ∃ α, boxScale d s * p < |Real.sqrt β / s * chartInv (a c) α|) :
    (specK β q e E).toReal ≤ epsMuE d s β p := by
  have hR := regConst_pos hs hd
  have hA1 := one_le_boxScale hs hd
  have hAg := boxScale_ge hs hd
  have h1 := one_le_sd (d := d) hs
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  set R := (regConst d s : ℝ)
  set A := boxScale d s
  set P := A * p with hPdef
  have hP : 0 ≤ P := by positivity
  have hPβ' : (s : ℝ) ^ 2 * P ^ 2 ≤ β := by
    have : 0 ≤ (s : ℝ) ^ 2 * P ^ 2 := by positivity
    linarith
  have hPp : 768 * R ^ 2 * p ^ 2 ≤ P ^ 2 := by
    have hA128 : 128 * R ≤ A := by
      have : 128 * R ≤ 128 * R * d * (s : ℝ) ^ d := by
        have : (1 : ℝ) ≤ d * (s : ℝ) ^ d := by nlinarith
        nlinarith
      linarith
    have : (128 * R) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (by positivity) hA128 2
    rw [hPdef, mul_pow]; nlinarith [sq_nonneg p]
  set θ := (s : ℝ) ^ 2 * P ^ 2 / (16 * R ^ 2 * β) with hθ
  have hθE : ∀ a ∈ E, θ ≤ Tloc q (merge q a e) := by
    intro a ha
    obtain ⟨c, hc⟩ := hbad a ha
    exact Tloc_ge_of_bad hs hd hβ hPp hP hPβ' q he a c hc
  have hup := specK_le_of_Tloc hβ.le q e hE θ hθE
  set ε := Real.sqrt (6 * ((s : ℝ) ^ 2 * p ^ 2 / β)) with hεdef
  have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
  have hε2 : ε ^ 2 = 6 * ((s : ℝ) ^ 2 * p ^ 2 / β) := Real.sq_sqrt (by positivity)
  set δ := 1 / Real.sqrt β with hδdef
  have hδ0 : 0 < δ := by positivity
  have hδ2 : δ ^ 2 = 1 / β := by rw [hδdef, div_pow, Real.sq_sqrt hβ.le, one_pow]
  have hlow := specZE_ge hβ.le hδ0 hε0 q (qd_ext_le hβ q he)
  have e4 : 4 / δ = 4 * Real.sqrt β := by rw [hδdef]; field_simp
  rw [e4] at hlow
  set F0 := Ffar q (merge q (fun _ => 1) e)
  set n := Fintype.card (BL d s N q)
  have hn : (n : ℝ) ≤ d * (s : ℝ) ^ d := card_BL_le q
  set v := (1 / ((Nat.ceil (4 * Real.sqrt β) + 1 : ℝ) ^ 4)) with hv
  have hv0 : 0 < v := by positivity
  have hv1 : v ≤ 1 := by
    rw [hv, div_le_one (by positivity)]
    exact one_le_pow₀ (by have : (0 : ℝ) ≤ Nat.ceil (4 * Real.sqrt β) := Nat.cast_nonneg _; linarith)
  have hvn : v ^ (d * s ^ d) ≤ v ^ n := pow_le_pow_of_le_one hv0.le hv1 (card_BL_le_nat q)
  set B := 8 * (δ + ε) ^ 2 * (4 * d * (n : ℝ))
  have hβB : β * B ≤ 32 * d * (d * (s : ℝ) ^ d) * (2 + 12 * ((s : ℝ) ^ 2 * p ^ 2)) := by
    have hsq : (δ + ε) ^ 2 ≤ 2 * δ ^ 2 + 2 * ε ^ 2 := by nlinarith [sq_nonneg (δ - ε)]
    have hb1 : β * (δ + ε) ^ 2 ≤ 2 + 12 * ((s : ℝ) ^ 2 * p ^ 2) := by
      have : β * (2 * δ ^ 2 + 2 * ε ^ 2) = 2 + 12 * ((s : ℝ) ^ 2 * p ^ 2) := by
        rw [hδ2, hε2]; field_simp; ring
      nlinarith
    have : β * B = 32 * d * n * (β * (δ + ε) ^ 2) := by ring
    rw [this]
    have h0 : 0 ≤ β * (δ + ε) ^ 2 := by positivity
    have : (32 : ℝ) * d * n ≤ 32 * d * (d * (s : ℝ) ^ d) := by nlinarith
    calc 32 * (d : ℝ) * n * (β * (δ + ε) ^ 2) ≤ 32 * d * (d * (s : ℝ) ^ d) * (β * (δ + ε) ^ 2) :=
          mul_le_mul_of_nonneg_right this h0
      _ ≤ _ := mul_le_mul_of_nonneg_left hb1 (by positivity)
  have hZpos : 0 < Real.exp (-(β * F0)) * Real.exp (-(β * B)) * v ^ n := by positivity
  refine hup.trans ?_
  rw [div_le_iff₀ (specZE_toReal_pos β q e)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow (by unfold epsMuE ZlowLoc; positivity))
  -- the far factor cancels
  have hθβ : β * θ = (s : ℝ) ^ 2 * (A * p) ^ 2 / (16 * R ^ 2) := by
    rw [hθ, ← hPdef]; field_simp
  unfold epsMuE ZlowLoc
  rw [hθβ]
  set X := (s : ℝ) ^ 2 * (A * p) ^ 2 / (16 * R ^ 2)
  set Y := 32 * (d : ℝ) * (d * (s : ℝ) ^ d) * (1 + 12 * ((s : ℝ) ^ 2 * p ^ 2))
  have hexp : Real.exp (-X) * Real.exp (-(β * F0)) * (Real.exp (-(8 * (4 * d * (d * (s : ℝ) ^ d)))) *
      v ^ (d * s ^ d)) ≤ Real.exp (-X + Y) * (Real.exp (-(β * F0)) * Real.exp (-(β * B)) * v ^ n) := by
    have hk : Real.exp (-(8 * (4 * d * (d * (s : ℝ) ^ d)))) ≤ Real.exp (Y - β * B) := by
      refine Real.exp_le_exp.mpr ?_
      have : Y = 32 * d * (d * (s : ℝ) ^ d) * (2 + 12 * ((s : ℝ) ^ 2 * p ^ 2)) -
          8 * (4 * d * (d * (s : ℝ) ^ d)) := by ring
      linarith
    have hBB : Real.exp (β * B) * Real.exp (-(β * B)) = 1 := by rw [← Real.exp_add]; simp
    have e1 : Real.exp (-X + Y) * (Real.exp (-(β * F0)) * Real.exp (-(β * B)) * v ^ n) =
        Real.exp (-X) * Real.exp (-(β * F0)) * (Real.exp (Y - β * B) * v ^ n) := by
      rw [show -X + Y = -X + (Y - β * B) + β * B by ring, Real.exp_add, Real.exp_add]
      calc Real.exp (-X) * Real.exp (Y - β * B) * Real.exp (β * B) *
            (Real.exp (-(β * F0)) * Real.exp (-(β * B)) * v ^ n)
          = Real.exp (-X) * Real.exp (-(β * F0)) * (Real.exp (Y - β * B) * v ^ n) *
            (Real.exp (β * B) * Real.exp (-(β * B))) := by ring
        _ = _ := by rw [hBB, mul_one]
    rw [e1]
    refine mul_le_mul_of_nonneg_left (mul_le_mul hk hvn (by positivity) (by positivity)) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact hexp

theorem locChart_apply (β : ℝ) (q : Block d N) (a : BL d s N q → SU2) (i : FreeIdxB d s N q) :
    (locChart β q a).ofLp i =
      Real.sqrt β / s * chartInv (a (eqvB d s N q i).1) (eqvB d s N q i).2 := rfl

/-- **Large field of the exterior chart law** (`large_field_μ`), uniform over `e ∈ G_p(q)`. -/
theorem largeFieldE_le (hs : 2 ≤ s) (hd : 2 ≤ d) {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p)
    (hPβ : 144 * ((s : ℝ) ^ 2 * (boxScale d s * p) ^ 2) ≤ β) (q : Block d N)
    {e : EL d s N q → SU2} (he : e ∈ ExtSmall β p q) :
    (locLawE β q e (boxB q (boxScale d s * p))ᶜ).toReal ≤ epsMuE d s β p := by
  have hS := (measurableSet_boxB (d := d) (s := s) (N := N) q (boxScale d s * p)).compl
  rw [locLawE, Measure.map_apply (measurable_locChart β q) hS]
  refine specK_bad_le hs hd hβ hp hPβ q he (measurable_locChart β q hS) fun a ha => ?_
  simp only [Set.mem_preimage, Set.mem_compl_iff, boxB, Set.mem_setOf_eq, not_forall, not_le] at ha
  obtain ⟨i, hi⟩ := ha
  exact ⟨(eqvB d s N q i).1, Or.inr ⟨(eqvB d s N q i).2, by rwa [locChart_apply] at hi⟩⟩

/-- **Block chart failure with exterior `e`** (`hemi`), uniform over `e ∈ G_p(q)`. -/
theorem hemiE_le (hs : 2 ≤ s) (hd : 2 ≤ d) {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p)
    (hPβ : 144 * ((s : ℝ) ^ 2 * (boxScale d s * p) ^ 2) ≤ β) (q : Block d N)
    {e : EL d s N q → SU2} (he : e ∈ ExtSmall β p q) :
    (specK β q e (lowerHemiB q)).toReal ≤ epsMuE d s β p :=
  specK_bad_le hs hd hβ hp hPβ q he (measurableSet_lowerHemiB q) fun a ha => by
    obtain ⟨c, hc⟩ := ha
    exact ⟨c, Or.inl hc⟩

/-- **Reference tail of the shifted Gaussian** (`large_field_ν`): the mean `m(e)` sits inside the
box with margin `≥ 128 regConst d s^d p`. -/
theorem gaussE_tail_le (hs : 2 ≤ s) (hd : 2 ≤ d) {β p : ℝ} (hp : 0 ≤ p) (q : Block d N)
    {e : EL d s N q → SU2} (he : e ∈ ExtSmall β p q) :
    (gaussE β q e (boxB q (boxScale d s * p))ᶜ).toReal ≤ epsNuE d s p := by
  have hR := regConst_pos hs hd
  have hc := coercLoc_pos hs hd
  have hM := meanConst_nonneg hs hd
  set M := meanConst d s
  set P := boxScale d s * p with hPdef
  set P' := P - M * p with hP'def
  have hP'g : 128 * regConst d s * d * (s : ℝ) ^ d * p ≤ P' := by
    rw [hP'def, hPdef, boxScale]; nlinarith
  have hP'0 : 0 ≤ P' := le_trans (by positivity) hP'g
  have hS := (measurableSet_boxB (d := d) (s := s) (N := N) q P).compl
  rw [gaussE_eq_map, Measure.map_apply (measurable_const_add _) hS]
  have hsub : (fun z => WithLp.toLp 2 (mE β q e) + z) ⁻¹' (boxB q P)ᶜ ⊆ (boxB q P')ᶜ := by
    intro z hz hz'
    apply hz
    intro i
    have hm := abs_mE_le hs hd hp q he i
    have hzi := hz' i
    simp only [WithLp.ofLp_add, Pi.add_apply]
    calc |mE β q e i + z.ofLp i| ≤ |mE β q e i| + |z.ofLp i| := abs_add_le _ _
      _ ≤ M * p + P' := add_le_add hm hzi
      _ = P := by rw [hP'def]; ring
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans ?_
  refine (gaussB_tail_le hs hd hP'0 q).trans ?_
  unfold epsNuE
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have h1 : (128 * regConst d s * d * (s : ℝ) ^ d * p) ^ 2 ≤ P' ^ 2 :=
    pow_le_pow_left₀ (by positivity) hP'g 2
  nlinarith

/-- **The exterior-uniform local bridge.**  For block `q` and exterior `e`: `K_q` is coercive with
`c_loc(d,s)`, the shifted mean solves `K_q m(e) = h(e)`, the block chart-failure mass is `≤ εL`,
and the chart law of the exact one-block kernel `specK e` is compared with the SHIFTED local
Gaussian `N(m(e), K_q⁻¹)` on the box `|y_i| ≤ P` (`GaussianComparisonBridge`: density
`w = r e^{−V}`, `|V| ≤ δ` on the box, both large-field masses `≤ εL`). -/
structure LocalBridgeE (d s N : ℕ) [NeZero s] [NeZero N] (q : Block d N) (β : ℝ)
    (e : EL d s N q → SU2) (P δ εL : ℝ) : Prop where
  β_pos : 0 < β
  K_coercive : ∀ y : FreeIdxB d s N q → ℝ, coercLoc d s * ∑ i, y i ^ 2 ≤ y ⬝ᵥ (Kq d s N q *ᵥ y)
  mean : Kq d s N q *ᵥ mE β q e = hE β q e
  hemi : (specK β q e (lowerHemiB q)).toReal ≤ εL
  cmp : Nonempty (GaussianComparisonBridge (locLawE β q e) (gaussE β q e) (boxB q P) δ εL)

/-- **STEP 6: the local bridge, uniformly over the small-field exterior set.**  For `s, d ≥ 2`,
every `N`, every block `q`, `β > 0`, `p ≥ 0`, `144 s²(A p)² ≤ β`, and EVERY exterior
`e ∈ G_p(q)`: a `LocalBridgeE` on the box `|y_i| ≤ A p` with `δ = δ_E(β, A p)` and
`εL = ε_E(β, p)` — functions of `(d, s, β, p)` only. -/
theorem localBridgeE_at (hs : 2 ≤ s) (hd : 2 ≤ d) {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p)
    (hPβ : 144 * ((s : ℝ) ^ 2 * (boxScale d s * p) ^ 2) ≤ β) (q : Block d N)
    {e : EL d s N q → SU2} (he : e ∈ ExtSmall β p q) :
    LocalBridgeE d s N q β e (boxScale d s * p) (deltaE d s β (boxScale d s * p)) (epsE d s β p) := by
  have hA1 := one_le_boxScale hs hd
  have hpP : p ≤ boxScale d s * p := by nlinarith
  exact {
    β_pos := hβ
    K_coercive := Kq_coercive q
    mean := Kq_mE β q e
    hemi := (hemiE_le hs hd hβ hp hPβ q he).trans (le_max_left _ _)
    cmp := ⟨{
      w := wE β q e
      w_meas := measurable_wE β q e
      w_nonneg := wE_nonneg β q e
      density := locLawE_density hβ q e
      Ω_meas := measurableSet_boxB q _
      r := rE β q e
      V := VE β q e
      small_field := fun y _ => wE_eq β q e y
      quad_approx := fun _ hy => VE_bound hs hd hβ hp hpP hPβ q he hy
      large_field_μ := (largeFieldE_le hs hd hβ hp hPβ q he).trans (le_max_left _ _)
      large_field_ν := (gaussE_tail_le hs hd hp q he).trans (le_max_right _ _) }⟩ }

/-! ## Part G. Limits, the measure of the exterior set, and the headline -/

open Filter Topology

omit [NeZero s] in
theorem eventually_scaled (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ β : ℝ in atTop, C * (β ^ (1 / 8 : ℝ)) ^ 2 ≤ β := by
  filter_upwards [eventually_ge_atTop (C ^ 2), eventually_ge_atTop (1 : ℝ)] with β hβ hβ1
  have hβ0 : 0 ≤ β := by linarith
  rw [show (β ^ (1 / 8 : ℝ)) ^ 2 = β ^ (1 / 4 : ℝ) by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ0]; norm_num]
  have h1 : C ≤ β ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, show C = Real.sqrt (C ^ 2) by rw [Real.sqrt_sq hC]]
    exact Real.sqrt_le_sqrt hβ
  have h2 : β ^ (1 / 2 : ℝ) * β ^ (1 / 4 : ℝ) ≤ β := by
    rw [← Real.rpow_add (by linarith)]
    calc β ^ (1 / 2 + 1 / 4 : ℝ) ≤ β ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
      _ = β := Real.rpow_one β
  have h3 : 0 ≤ β ^ (1 / 4 : ℝ) := Real.rpow_nonneg hβ0 _
  nlinarith

omit [NeZero s] in
theorem eventually_boxβ :
    ∀ᶠ β : ℝ in atTop, 144 * ((s : ℝ) ^ 2 * (boxScale d s * β ^ (1 / 8 : ℝ)) ^ 2) ≤ β := by
  filter_upwards [eventually_scaled (144 * (s : ℝ) ^ 2 * boxScale d s ^ 2) (by positivity)]
    with β hβ
  calc 144 * ((s : ℝ) ^ 2 * (boxScale d s * β ^ (1 / 8 : ℝ)) ^ 2)
      = 144 * (s : ℝ) ^ 2 * boxScale d s ^ 2 * (β ^ (1 / 8 : ℝ)) ^ 2 := by ring
    _ ≤ β := hβ

omit [NeZero s] in
/-- **`δ_E(β, A β^{1/8}) → 0`.** -/
theorem tendsto_deltaE (hs : 2 ≤ s) (hd : 2 ≤ d) :
    Tendsto (fun β : ℝ => deltaE d s β (boxScale d s * β ^ (1 / 8 : ℝ))) atTop (𝓝 0) := by
  have hK := foldConst_pos (s := s) hs hd
  set A := boxScale d s
  have h1 : Tendsto (fun β : ℝ => β ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have h2 : Tendsto (fun β : ℝ => β ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have he : Tendsto (fun β : ℝ => Real.exp (-(β / foldConst d s))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const hK)
  have hl : Tendsto (fun β : ℝ => Real.log (1 + Real.exp (-(β / foldConst d s)))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
    · filter_upwards with β
      exact Real.log_nonneg (by linarith [Real.exp_pos (-(β / foldConst d s))])
    · filter_upwards with β
      have := Real.log_le_sub_one_of_pos
        (show 0 < 1 + Real.exp (-(β / foldConst d s)) by positivity)
      linarith
  have h := ((h1.const_mul (2 * 42 * (s : ℝ) ^ 3 * A ^ 3 * (4 * d * (d * (s : ℝ) ^ d)))).add
    (h2.const_mul (6 * (d * (s : ℝ) ^ d) * (s : ℝ) ^ 2 * A ^ 2))).add (hl.const_mul (d * (s : ℝ) ^ d))
  rw [mul_zero, mul_zero, mul_zero, add_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  unfold deltaE
  have e1 : (β ^ (1 / 8 : ℝ)) ^ 3 / Real.sqrt β = β ^ (-(1 / 8 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hβ.le, ← Real.rpow_sub hβ]
    norm_num
  have e2 : (β ^ (1 / 8 : ℝ)) ^ 2 / β = β ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ.le]
    have : β ^ ((1 / 8 : ℝ) * ((2 : ℕ) : ℝ)) / β = β ^ ((1 / 8 : ℝ) * ((2 : ℕ) : ℝ)) / β ^ (1 : ℝ) := by
      rw [Real.rpow_one]
    rw [this, ← Real.rpow_sub hβ]
    norm_num
  rw [mul_pow, mul_pow, show (s : ℝ) ^ 3 * (A ^ 3 * (β ^ (1 / 8 : ℝ)) ^ 3) / Real.sqrt β =
      (s : ℝ) ^ 3 * A ^ 3 * ((β ^ (1 / 8 : ℝ)) ^ 3 / Real.sqrt β) by ring,
    show (s : ℝ) ^ 2 * (A ^ 2 * (β ^ (1 / 8 : ℝ)) ^ 2) / β =
      (s : ℝ) ^ 2 * A ^ 2 * ((β ^ (1 / 8 : ℝ)) ^ 2 / β) by ring, e1, e2]
  ring

omit [NeZero s] in
/-- **`ε_E(β, β^{1/8}) → 0`.** -/
theorem tendsto_epsE (hs : 2 ≤ s) (hd : 2 ≤ d) :
    Tendsto (fun β : ℝ => epsE d s β (β ^ (1 / 8 : ℝ))) atTop (𝓝 0) := by
  have hR := regConst_pos hs hd
  have hc := coercLoc_pos hs hd
  have hAg := boxScale_ge hs hd
  have h1 := one_le_sd (d := d) hs
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  set R := (regConst d s : ℝ)
  set A := boxScale d s
  have hp2 : ∀ β : ℝ, 0 ≤ β → (β ^ (1 / 8 : ℝ)) ^ 2 = β ^ (1 / 4 : ℝ) := fun β hβ => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ]; norm_num
  have hx : Tendsto (fun β : ℝ => β ^ (1 / 4 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  -- the block large-field term
  set a := (s : ℝ) ^ 2 * A ^ 2 / (16 * R ^ 2) - 12 * (32 * d * (d * (s : ℝ) ^ d)) * (s : ℝ) ^ 2
    with hadef
  have ha : 0 < a := by
    have hA2 : (128 * R * d * (s : ℝ) ^ d) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (by positivity) hAg 2
    have k : (s : ℝ) ^ 2 * A ^ 2 / (16 * R ^ 2) ≥ 1024 * (s : ℝ) ^ 2 * d ^ 2 * ((s : ℝ) ^ d) ^ 2 := by
      rw [ge_iff_le, le_div_iff₀ (by positivity)]
      have : (s : ℝ) ^ 2 * (128 * R * d * (s : ℝ) ^ d) ^ 2 ≤ (s : ℝ) ^ 2 * A ^ 2 :=
        mul_le_mul_of_nonneg_left hA2 (by positivity)
      nlinarith
    have k2 : (s : ℝ) ^ d ≤ ((s : ℝ) ^ d) ^ 2 := by nlinarith
    have k3 : 0 < (s : ℝ) ^ 2 * d ^ 2 := by positivity
    rw [hadef]; nlinarith
  have hμ : Tendsto (fun β : ℝ => epsMuE d s β (β ^ (1 / 8 : ℝ))) atTop (𝓝 0) := by
    have hT := tendsto_exp_div_ZlowLoc (d := d) (s := s) (A := Real.exp (32 * d * (d * (s : ℝ) ^ d))) ha
    refine hT.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with β hβ
    unfold epsMuE
    congr 1
    rw [← Real.exp_add, mul_pow, hp2 β hβ]
    congr 1
    rw [hadef]; ring
  have hν : Tendsto (fun β : ℝ => epsNuE d s (β ^ (1 / 8 : ℝ))) atTop (𝓝 0) := by
    set k := (128 * R * d * (s : ℝ) ^ d) ^ 2 * coercLoc d s / 2
    have hk : 0 < k := by positivity
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hx.const_mul_atTop hk)).const_mul
      (2 * (3 * (d * (s : ℝ) ^ d)))
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with β hβ
    simp only [Function.comp, epsNuE]
    congr 2
    rw [mul_pow, hp2 β hβ]; ring
  have := hμ.max hν
  rw [max_self] at this
  exact this

/-- **The small-field exterior set has probability `≥ 1 − ε_hemi − ε_large` under the exact
coarse-conditioned Wilson law at coarse field `1`** (the law with respect to which `specK` is
DLR-consistent).  The bound is Stage 6's (it depends on `N` through `Zlow`). -/
theorem extSmall_prob_ge (hs : 2 ≤ s) (hd : 2 ≤ d) {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p)
    (hpβ : (s : ℝ) ^ 2 * p ^ 2 ≤ β) (q : Block d N) :
    1 - epsHemi d s N β - epsLargeExact d s N β p ≤
      (condLaw5 β (fun _ => 1) {W : Link d s N → SU2 | extOf q W ∈ ExtSmall β p q}).toReal := by
  set μ := condLaw5 (d := d) (s := s) (N := N) β (fun _ => 1)
  set S := {W : Link d s N → SU2 | extOf q W ∈ ExtSmall β p q}
  set Ah := lowerHemi (oneCfg (d := d) (s := s) (N := N))
  set Bl := (fluctCoord (oneCfg (d := d) (s := s) (N := N)) β) ⁻¹' (smallField p)ᶜ
  have hsub : Sᶜ ⊆ Ah ∪ Bl := by
    intro W hW
    simp only [S, Set.mem_compl_iff, Set.mem_setOf_eq, ExtSmall, extOf, not_forall] at hW
    obtain ⟨c, hc⟩ := hW
    by_cases ha : 0 < (W c.1.1.1).a0
    · right
      have : ∃ α, ¬ |Real.sqrt β / s * chartInv (W c.1.1.1) α| ≤ p := by
        by_contra hcon; push Not at hcon; exact hc ⟨ha, hcon⟩
      obtain ⟨α, hα⟩ := this
      simp only [Bl, Set.mem_preimage, Set.mem_compl_iff, smallField, Set.mem_setOf_eq, not_forall]
      exact ⟨(c.1.1.1, α), by simp only [fluctCoord, mul_inv_oneCfg]; exact hα⟩
    · left
      push Not at ha
      exact ⟨c.1.1.1, by rw [mul_inv_oneCfg]; exact ha⟩
  have hA : μ.real Ah ≤ epsHemi d s N β := by
    have := hemi_le (d := d) (s := s) (N := N) hs hd hβ
    rwa [coarseV_oneCfg] at this
  have hB : μ.real Bl ≤ epsLargeExact d s N β p := by
    have := largeField_exact_le (d := d) (s := s) (N := N) hs hd hβ hp hpβ
    rw [stage5FluctLaw, Measure.map_apply (measurable_fluctCoord _ β)
      (smallField_measurable p).compl, coarseV_oneCfg] at this
    exact this
  have h1 : (1 : ℝ) ≤ μ.real S + μ.real Ah + μ.real Bl := by
    calc (1 : ℝ) = μ.real Set.univ := by simp
      _ ≤ μ.real (S ∪ (Ah ∪ Bl)) := measureReal_mono (fun W _ => by
          by_cases h : W ∈ S
          · exact Or.inl h
          · exact Or.inr (hsub h))
      _ ≤ μ.real S + μ.real (Ah ∪ Bl) := measureReal_union_le _ _
      _ ≤ μ.real S + (μ.real Ah + μ.real Bl) := by gcongr; exact measureReal_union_le _ _
      _ = _ := by ring
  show 1 - epsHemi d s N β - epsLargeExact d s N β p ≤ μ.real S
  linarith

/-- **Probability → 1.**  For fixed `N` and every block `q`, the probability of the small-field
exterior set `G_{β^{1/8}}(q)` under the coarse-conditioned law tends to `1` as `β → ∞`. -/
theorem tendsto_extSmall_prob (hs : 2 ≤ s) (hd : 2 ≤ d) (q : Block d N) :
    Tendsto (fun β : ℝ => (condLaw5 β (fun _ => 1)
      {W : Link d s N → SU2 | extOf q W ∈ ExtSmall β (β ^ (1 / 8 : ℝ)) q}).toReal) atTop (𝓝 1) := by
  have h6 := tendsto_eps6 (d := d) (s := s) (N := N) hs hd
  have hlow : Tendsto (fun β : ℝ => 1 - 2 * eps6 d s N β (β ^ (1 / 8 : ℝ))) atTop (𝓝 1) := by
    have := (h6.const_mul 2).const_sub 1
    rwa [mul_zero, sub_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_spβ (s := s), eventually_gt_atTop (0 : ℝ)] with β hspβ hβ
    have hp : 0 ≤ β ^ (1 / 8 : ℝ) := Real.rpow_nonneg hβ.le _
    have hsq : 0 ≤ (s : ℝ) ^ 2 * (β ^ (1 / 8 : ℝ)) ^ 2 := by positivity
    have h := extSmall_prob_ge hs hd hβ hp (by linarith) q
    have k1 : epsHemi d s N β ≤ eps6 d s N β (β ^ (1 / 8 : ℝ)) := le_max_left _ _
    have k2 : epsLargeExact d s N β (β ^ (1 / 8 : ℝ)) ≤ eps6 d s N β (β ^ (1 / 8 : ℝ)) :=
      (le_max_left _ _).trans (le_max_right _ _)
    linarith
  · filter_upwards with β
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

/-- **HEADLINE (Stage 9): the exterior-uniform local bridge.**  For `s, d ≥ 2` there is ONE
β-threshold such that for every larger `β`, for EVERY torus size `L`, EVERY block `q` of
`(ℤ/sLℤ)^d`, and EVERY exterior `e` in the small-field set `G_p(q)` with `p = β^{1/8}`:
the one-block kernel `specK β q e` (a version of the block's conditional law given `e`) satisfies
a `LocalBridgeE` with the SHIFTED Gaussian `N(m(e), K_q⁻¹)` on the box `|y_i| ≤ A p`,
`δ = δ_E(β, A p)`, `εL = ε_E(β, p)`, and the mean obeys `|m(e)_i| ≤ M(d,s) p`.  Both `δ_E` and
`ε_E` tend to `0`, and for each fixed `L` and block the exterior set has probability `→ 1`.
That probability is controlled only for fixed `L` (through Stage 6's `Zlow`); at fixed `β` it is
expected to go to `0` as `L → ∞`.  The N-uniform bridge therefore sits on sets whose measure is
not N-uniform. -/
theorem localBridge_uniform (hs : 2 ≤ s) (hd : 2 ≤ d) :
    (∀ᶠ β : ℝ in atTop, ∀ (L : ℕ) [NeZero L] (q : Block d L) (e : EL d s L q → SU2),
      e ∈ ExtSmall β (β ^ (1 / 8 : ℝ)) q →
      LocalBridgeE d s L q β e (boxScale d s * β ^ (1 / 8 : ℝ))
          (deltaE d s β (boxScale d s * β ^ (1 / 8 : ℝ))) (epsE d s β (β ^ (1 / 8 : ℝ))) ∧
        ∀ i, |mE β q e i| ≤ meanConst d s * β ^ (1 / 8 : ℝ)) ∧
    Tendsto (fun β : ℝ => deltaE d s β (boxScale d s * β ^ (1 / 8 : ℝ))) atTop (𝓝 0) ∧
    Tendsto (fun β : ℝ => epsE d s β (β ^ (1 / 8 : ℝ))) atTop (𝓝 0) ∧
    (∀ (L : ℕ) [NeZero L] (q : Block d L),
      Tendsto (fun β : ℝ => (condLaw5 β (fun _ => 1)
        {W : Link d s L → SU2 | extOf q W ∈ ExtSmall β (β ^ (1 / 8 : ℝ)) q}).toReal) atTop (𝓝 1)) := by
  refine ⟨?_, tendsto_deltaE hs hd, tendsto_epsE hs hd, fun L _ q => tendsto_extSmall_prob hs hd q⟩
  filter_upwards [eventually_boxβ (d := d) (s := s), eventually_gt_atTop (0 : ℝ)] with β hb hβ
  intro L _ q e he
  have hp : 0 ≤ β ^ (1 / 8 : ℝ) := Real.rpow_nonneg hβ.le _
  exact ⟨localBridgeE_at hs hd hβ hp hb q he, abs_mE_le hs hd hp q he⟩

/-! ### Non-vacuity checks -/

/-- The trivial exterior lies in `G_p(q)` for every `p ≥ 0` (so `G_p(q)` is non-empty and contains
Stage 8's exterior). -/
theorem one_mem_ExtSmall {β p : ℝ} (hp : 0 ≤ p) (q : Block d N) :
    (fun _ => (1 : SU2)) ∈ ExtSmall (d := d) (s := s) (N := N) β p q := by
  intro c
  refine ⟨?_, fun α => ?_⟩
  · show (0 : ℝ) < (1 : SU2).a0
    rw [← BalabanStage4Regularity.one_def]; simp [SU2.one]
  · show |Real.sqrt β / s * chartInv (1 : SU2) α| ≤ p
    rw [chartInv_one]; simpa using hp

/-- At the trivial exterior the linear term and the mean vanish: Stage 9 reduces to Stage 8's
centred Gaussian `N(0, K_q⁻¹)` (on a larger box). -/
theorem mE_one (β : ℝ) (q : Block d N) : mE (s := s) β q (fun _ => (1 : SU2)) = 0 := by
  have hU : extU (d := d) (s := s) (N := N) β q (fun _ => 1) = 0 := by
    funext i; unfold extU; split_ifs <;> simp [chartInv_one]
  have hh : hE (d := d) (s := s) (N := N) β q (fun _ => 1) = 0 := by
    funext i; simp [hE, hU]
  simp [mE, hh]

/-! ### The a.e. anchor: DLR restricted to the exterior set -/

theorem measurableSet_ExtSmall (β p : ℝ) (q : Block d N) :
    MeasurableSet (ExtSmall (d := d) (s := s) (N := N) β p q) := by
  have : ExtSmall (d := d) (s := s) (N := N) β p q = ⋂ c, ({e : EL d s N q → SU2 | 0 < (e c).a0} ∩
      ⋂ α, {e : EL d s N q → SU2 | |Real.sqrt β / s * chartInv (e c) α| ≤ p}) := by
    ext e; simp [ExtSmall]
  rw [this]
  refine MeasurableSet.iInter fun c => (measurableSet_lt measurable_const
    (SU2.measurable_a0.comp (measurable_pi_apply c))).inter
    (MeasurableSet.iInter fun α => measurableSet_le ?_ measurable_const)
  exact continuous_abs.measurable.comp (measurable_const.mul
    ((measurable_pi_apply α).comp (measurable_chartInv.comp (measurable_pi_apply c))))

theorem extOf_merge (q : Block d N) (a : BL d s N q → SU2) (e : EL d s N q → SU2) :
    extOf q (merge q a e) = e := by
  funext c
  simp only [extOf]
  rw [merge, freeCfg_free _ ⟨c.1.1.2, c.1.2⟩]
  simp [eSplitB, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, c.2]

/-- **DLR on the exterior set.**  For every measurable `F ≥ 0`,
`E[1_G(ext W) F(W)] = E[1_G(ext W) ∫ F(a ∪ ext W) dspecK(ext W)(a)]` under the coarse-conditioned
law.  Restricted to `G = G_p(q)`, the block's conditional law is `specK`; since the bridge holds at
every `e ∈ G`, any version of the conditional law agreeing with `specK` a.e. on `G` inherits it
a.e. on `G`. -/
theorem condLaw5_DLR_ExtSmall (β p : ℝ) (q : Block d N) (F : (Link d s N → SU2) → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ W, (ExtSmall β p q).indicator (fun _ => (1 : ℝ≥0∞)) (extOf q W) * F W
        ∂condLaw5 β (fun _ => 1) =
      ∫⁻ W, (ExtSmall β p q).indicator (fun _ => (1 : ℝ≥0∞)) (extOf q W) *
        ∫⁻ a, F (merge q a (extOf q W)) ∂specK β q (extOf q W) ∂condLaw5 β (fun _ => 1) := by
  have hG := measurableSet_ExtSmall (d := d) (s := s) (N := N) β p q
  have hI : Measurable fun W : Link d s N → SU2 =>
      (ExtSmall β p q).indicator (fun _ => (1 : ℝ≥0∞)) (extOf q W) :=
    (measurable_const.indicator hG).comp (measurable_extOf q)
  rw [condLaw5_DLR β q (fun W => (ExtSmall β p q).indicator (fun _ => (1 : ℝ≥0∞)) (extOf q W) * F W)
    (hI.mul hF)]
  refine lintegral_congr fun W => ?_
  simp only [extOf_merge]
  exact lintegral_const_mul _
    (show Measurable fun a => F (merge q a (extOf q W)) from hF.comp (measurable_merge_left q _))

/-! ## Axiom audit -/

#print axioms MathIR.YM.BalabanStage9.abs_extU_le
#print axioms MathIR.YM.BalabanStage9.abs_fullY_le
#print axioms MathIR.YM.BalabanStage9.merge_lift_eq
#print axioms MathIR.YM.BalabanStage9.fineCfg_congr
#print axioms MathIR.YM.BalabanStage9.wilson_quad_diff_loc
#print axioms MathIR.YM.BalabanStage9.axialK_transpose
#print axioms MathIR.YM.BalabanStage9.Kq_transpose
#print axioms MathIR.YM.BalabanStage9.dot_mulVec_symm
#print axioms MathIR.YM.BalabanStage9.quad_add
#print axioms MathIR.YM.BalabanStage9.quad_sub
#print axioms MathIR.YM.BalabanStage9.Kq_isUnit
#print axioms MathIR.YM.BalabanStage9.Kq_mE
#print axioms MathIR.YM.BalabanStage9.extY_dot
#print axioms MathIR.YM.BalabanStage9.quad_split
#print axioms MathIR.YM.BalabanStage9.complete_square
#print axioms MathIR.YM.BalabanStage9.SE_eq
#print axioms MathIR.YM.BalabanStage9.extY_zero
#print axioms MathIR.YM.BalabanStage9.quadE_bound
#print axioms MathIR.YM.BalabanStage9.axialK_row_abs_le
#print axioms MathIR.YM.BalabanStage9.abs_hE_le
#print axioms MathIR.YM.BalabanStage9.abs_mE_le
#print axioms MathIR.YM.BalabanStage9.foldE_bounds
#print axioms MathIR.YM.BalabanStage9.foldE_pos
#print axioms MathIR.YM.BalabanStage9.specZE_toReal_pos
#print axioms MathIR.YM.BalabanStage9.measurable_mLocE
#print axioms MathIR.YM.BalabanStage9.mLocE_nonneg
#print axioms MathIR.YM.BalabanStage9.lintegral_locLawE
#print axioms MathIR.YM.BalabanStage9.locLawE_eq
#print axioms MathIR.YM.BalabanStage9.multivariateGaussian_shift
#print axioms MathIR.YM.BalabanStage9.withDensity_map_add
#print axioms MathIR.YM.BalabanStage9.gaussE_eq_map
#print axioms MathIR.YM.BalabanStage9.gaussE_eq_withDensity
#print axioms MathIR.YM.BalabanStage9.measurable_wE
#print axioms MathIR.YM.BalabanStage9.wE_nonneg
#print axioms MathIR.YM.BalabanStage9.locLawE_density
#print axioms MathIR.YM.BalabanStage9.wE_eq
#print axioms MathIR.YM.BalabanStage9.wilsonDev_split
#print axioms MathIR.YM.BalabanStage9.Tloc_nonneg
#print axioms MathIR.YM.BalabanStage9.Ffar_merge
#print axioms MathIR.YM.BalabanStage9.linkPos_swap
#print axioms MathIR.YM.BalabanStage9.Tch_swap
#print axioms MathIR.YM.BalabanStage9.halfTr_le_Tloc
#print axioms MathIR.YM.BalabanStage9.qd_merge_off
#print axioms MathIR.YM.BalabanStage9.qd_le_sqrt_halfTr
#print axioms MathIR.YM.BalabanStage9.qd_link_le_Tloc
#print axioms MathIR.YM.BalabanStage9.qd_ext_le
#print axioms MathIR.YM.BalabanStage9.qd_sq_ge_of_bad
#print axioms MathIR.YM.BalabanStage9.Tloc_ge_of_bad
#print axioms MathIR.YM.BalabanStage9.qd_merge_le
#print axioms MathIR.YM.BalabanStage9.specZE_ge
#print axioms MathIR.YM.BalabanStage9.specK_le_of_Tloc
#print axioms MathIR.YM.BalabanStage9.meanConst_nonneg
#print axioms MathIR.YM.BalabanStage9.boxScale_ge
#print axioms MathIR.YM.BalabanStage9.one_le_sd
#print axioms MathIR.YM.BalabanStage9.one_le_boxScale
#print axioms MathIR.YM.BalabanStage9.VE_bound
#print axioms MathIR.YM.BalabanStage9.specK_bad_le
#print axioms MathIR.YM.BalabanStage9.locChart_apply
#print axioms MathIR.YM.BalabanStage9.largeFieldE_le
#print axioms MathIR.YM.BalabanStage9.hemiE_le
#print axioms MathIR.YM.BalabanStage9.gaussE_tail_le
#print axioms MathIR.YM.BalabanStage9.localBridgeE_at
#print axioms MathIR.YM.BalabanStage9.eventually_scaled
#print axioms MathIR.YM.BalabanStage9.eventually_boxβ
#print axioms MathIR.YM.BalabanStage9.tendsto_deltaE
#print axioms MathIR.YM.BalabanStage9.tendsto_epsE
#print axioms MathIR.YM.BalabanStage9.extSmall_prob_ge
#print axioms MathIR.YM.BalabanStage9.tendsto_extSmall_prob
#print axioms MathIR.YM.BalabanStage9.localBridge_uniform
#print axioms MathIR.YM.BalabanStage9.one_mem_ExtSmall
#print axioms MathIR.YM.BalabanStage9.mE_one
#print axioms MathIR.YM.BalabanStage9.measurableSet_ExtSmall
#print axioms MathIR.YM.BalabanStage9.extOf_merge
#print axioms MathIR.YM.BalabanStage9.condLaw5_DLR_ExtSmall

end MathIR.YM.BalabanStage9
