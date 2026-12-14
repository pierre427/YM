/-
  MathIR/YM/BalabanStage3BackgroundField.lean
  -------------------------------------------
  Bałaban programme, Stage 3 (bridge round 2, 2026-12-02).  `leanprover/lean4:v4.32.0`, Mathlib.
  Builds on `BalabanStage1BlockPropagator`, `BalabanStage2MultiscalePropagator`
  (`sym_combes_thomas`, `rgOp_coercive`), `SU2WilsonMeasureAndGaugeBridge` (the quaternion `SU2`)
  and `BalabanInterface` (`BalabanHardModeBound`).  Report: `ym_bridge_round2/BALABAN_STAGE3_REPORT.md`.

  Background-field propagators at ONE scale on the actual `SU(2)` lattice gauge field, on the
  `d`-dimensional periodic torus `(ℤ/sNℤ)^d` (any `d`; the intended instance is the isotropic 4D
  torus `d = 4`), block side `s`, in Bałaban's block units, plus the NAMED bridge estimate that
  ties the Wilson conditional law to the reference propagator.

  Kernel-checked (axioms `propext, Classical.choice, Quot.sound` only):
  1. Operator.  `adMat` (adjoint rotation matrix of a unit quaternion; `‖Ad q − 1‖²_F = 8(1−a0²)
     ≤ 8‖q−1‖²`, entries `≤ 1`), `covDiff` (`(D_U f)(x,i) = Ad(U_{x,i}) f(x+e_i) − f(x)`),
     `covLap = D_U* D_U`, `bgOp R a = s²(−Δ_U) + a s^d Q*Q` (componentwise `Q`), and the
     1-form operator `oneFormOp` (block-diagonal in `μ`).  Gauge fixing: background Feynman gauge
     (`ξ = 1`, gauge function `δ_U A`); at `U ≡ 1` the 1-form form is exactly
     `s²(‖dA‖² + ‖δA‖²) + a s^d ∑‖QA_μ‖²` (`oneFormOp_trivial_quadForm`).
  2. Small-field coercivity.  `covDirichlet_ge`, `bgOp_coercive_gen`, `bgOp_coercive`: if every
     link obeys `‖U_ℓ − 1‖ ≤ ε/s` (`SmallLinks`, `0 < ε ≤ 1`) then
     `(c₀ − Cε)‖f‖² ≤ ⟨f, H_s^U(a) f⟩` with `c₀ = min(1,a)`, `C = min(1,a) + 8d`, uniform in `N`, and in `s` AT FIXED BLOCK-UNIT `ε` (the
     fine-link hypothesis `ε/s` tightens as `s` grows).
  3. Decay.  `gram_hopping`, `bgOp_hopping`, `bgOp_decay_gen`, `oneFormOp_decay_gen`, headlines
     `balaban_stage3_background_propagator`, `balaban_stage3_oneForm_propagator`:
     `|H⁻¹(p,q)| ≤ (2/m) e^{−η_U |x_p−x_q|₁/s}`, `m = c₀ − Cε`, `η_U = min(1/d, √(m/(2(16d + a d²))))`.
     `perturbed_decay`: the same survives a symmetric perturbation `K` (curvature terms, FP).
  4. Bridge.  `GaussianComparisonBridge` (generic), `ratio_le`, `expect_le`
     (`|E_μ F − E_ν F| ≤ K(θ(δ,ε) + 2ε)`, `θ = e^{2δ}/(1−ε) − 1`), the NAMED hypothesis
     `WilsonBackgroundBridge` (concrete: actual Wilson action `wilsonDev`, gnomonic chart, block
     constraint, background gauge-fixing term, Haar Jacobian, FP determinant pinned to 0, density
     pinned on the whole chart domain, reference `N(0,(H_s^U)⁻¹)`), `condLaw_eq`, and the
     implication to the H1 form `hardModeBound_of_bridge` / `h1_of_wilsonBackgroundBridge`,
     conditional on the representation hypothesis `HardModeRepresentation` (C1 + C3).
     Disclosed trivial witnesses: `GaussianComparisonBridge.boxWitness` (generic box-only
     shape) and `HardModeRepresentation.trivial` (constant `F_h`, which makes `href` = H1-res).
     Guards `β_pos`, `a_pos`, `H_posDef` exclude the degenerate (`refGauss = dirac 0`) witness;
     `oneFormOp_posDef_of_smallLinks` shows they hold in the intended regime.  Convention:
     `conj_pure` proves `U·(0,v)·U⁻¹ = (0, adMat(U⁻¹) v)` under `SU2.mul`, so the bridge uses
     `adT U = adMat ∘ inv ∘ U`.

  Non-vacuity: `d = 4, a = 1`: `c₀ = 1`, `C = 33`, coercive for `ε < 1/33`; `ε ≤ 1/66` gives
  `m ≥ 1/2` (`bgCoerc_ge_half`), `η_U ≥ √(1/320) ≈ 0.0559` per block, decay informative beyond
  `ln 2/η_U ≈ 12.4` blocks.  `θ(δ,ε) ≤ (2δ+ε)e^{2δ}/(1−ε)` (`bridgeTheta_le`).

  classification: derived_lemma (operator, coercivity, decay, bridge consequences) +
  interface_definition (`WilsonBackgroundBridge`, `HardModeRepresentation`).  Classical.
  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - The bridge `WilsonBackgroundBridge` is a HYPOTHESIS, not a theorem; no instance is
    constructed, and it is not known to be satisfiable for the actual Wilson law.  Its global
    `δ`, `εL` are extensive in the number of fine links (`≈ d s^d` per block), so it can only
    be informative on `O(1)` blocks with `s = O(1)`.  It concerns the `ξ = 1` gauge-averaged
    density WITHOUT Faddeev–Popov determinant, conditioned on links in the chart hemisphere;
    `large_field_ref` is not discharged (expected from `G_U(p,p) ≤ 2/m` + Gaussian tail).
  - `HardModeRepresentation` (observables C1, split identification C3, coarse-field average,
    quaternion-`SU2` vs `SU2Mat` stack bridge) is assumed; so H1 is NOT derived for the Wilson law.
    As stated it has the trivial constant witness, so it carries C3 content only once `F_h` is
    required to be a fixed linearisation map (not formalised).
  - The small-field hypothesis is on LINKS (gauge-dependent).  Plaquette smallness implies it
    only after Bałaban's regularity lemma in a suitable gauge, which is not proved here.  Gauge
    covariance of `−Δ_U` is not formalised, and the componentwise `Q` is not gauge covariant.
  - The 1-form operator omits the curvature commutator terms of the true background Hessian
    `D_U*D_U + D_U D_U*`; they enter only through `perturbed_decay` with an assumed bound.
  - The Faddeev–Popov determinant is omitted (pinned to 0); the Haar Jacobian formula and the
    Gaussian Lebesgue density are [written].  Bałaban's line averaging and non-linear `Q(U)` are not formalised.
  - Single scale; no induction, no UV stability, no mass gap, nothing about H2 or the infrared.
  - Stage 2 Gaussian results remain CALIBRATION; here they enter only as the coercivity input
    `rgOp_coercive` and (optionally) as the reference bound `href` of the H1 implication.
  - Does NOT verify `src/mlx2/` inference runtime code (`scope: "mlx2_runtime"` is separate).
-/
import MathIR.YM.BalabanStage2MultiscalePropagator
import MathIR.YM.SU2WilsonMeasureAndGaugeBridge
import MathIR.YM.BalabanInterface
import Mathlib.Probability.Distributions.Gaussian.Multivariate

set_option maxHeartbeats 400000
set_option autoImplicit false

open scoped BigOperators Matrix
open Finset
open MeasureTheory ProbabilityTheory

namespace MathIR.YM.BalabanStage3BackgroundField

open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage2MultiscalePropagator
open MathIR.YM.SU2WilsonMeasureAndGauge

/-! ## 1. The adjoint representation of the actual `SU(2)` -/

/-- Adjoint (rotation) matrix of a unit quaternion. -/
def adMat (q : SU2) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![q.a0 ^ 2 + q.a1 ^ 2 - q.a2 ^ 2 - q.a3 ^ 2, 2 * (q.a1 * q.a2 - q.a0 * q.a3),
      2 * (q.a1 * q.a3 + q.a0 * q.a2);
    2 * (q.a1 * q.a2 + q.a0 * q.a3), q.a0 ^ 2 - q.a1 ^ 2 + q.a2 ^ 2 - q.a3 ^ 2,
      2 * (q.a2 * q.a3 - q.a0 * q.a1);
    2 * (q.a1 * q.a3 - q.a0 * q.a2), 2 * (q.a2 * q.a3 + q.a0 * q.a1),
      q.a0 ^ 2 - q.a1 ^ 2 - q.a2 ^ 2 + q.a3 ^ 2]

theorem adMat_one : adMat SU2.one = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [adMat, SU2.one]

/-- Chordal distance squared of `q` to the identity, `‖q − 1‖²_{ℝ⁴} = 2(1 − ½tr q)`. -/
def chord (q : SU2) : ℝ := 2 * (1 - q.a0)

theorem adMat_frob (q : SU2) :
    ∑ α : Fin 3, ∑ β : Fin 3, (adMat q - 1) α β ^ 2 = 8 * (1 - q.a0 ^ 2) := by
  have h := q.norm_sq
  have e : ∑ α : Fin 3, ∑ β : Fin 3, (adMat q - 1) α β ^ 2 =
      3 * (q.a0 ^ 2 + q.a1 ^ 2 + q.a2 ^ 2 + q.a3 ^ 2) ^ 2 -
        2 * (4 * q.a0 ^ 2 - (q.a0 ^ 2 + q.a1 ^ 2 + q.a2 ^ 2 + q.a3 ^ 2)) + 3 := by
    simp [Fin.sum_univ_three, adMat, Matrix.one_apply]
    ring
  rw [e, h]; ring

theorem adMat_frob_le (q : SU2) :
    ∑ α : Fin 3, ∑ β : Fin 3, (adMat q - 1) α β ^ 2 ≤ 8 * chord q := by
  rw [adMat_frob]
  have h := q.norm_sq
  have hsq : q.a0 ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg q.a1, sq_nonneg q.a2, sq_nonneg q.a3]
  have h1 : q.a0 ≤ 1 := by nlinarith [sq_nonneg (q.a0 - 1)]
  have h2 : -1 ≤ q.a0 := by nlinarith [sq_nonneg (q.a0 + 1)]
  unfold chord; nlinarith

theorem adMat_entry_le (q : SU2) (α β : Fin 3) : |adMat q α β| ≤ 1 := by
  have h := q.norm_sq
  rw [abs_le]
  fin_cases α <;> fin_cases β <;> simp [adMat] <;> constructor <;>
    nlinarith [sq_nonneg (q.a1 - q.a2), sq_nonneg (q.a1 + q.a2), sq_nonneg (q.a0 - q.a3),
      sq_nonneg (q.a0 + q.a3), sq_nonneg (q.a1 - q.a3), sq_nonneg (q.a1 + q.a3),
      sq_nonneg (q.a0 - q.a2), sq_nonneg (q.a0 + q.a2), sq_nonneg (q.a2 - q.a3),
      sq_nonneg (q.a2 + q.a3), sq_nonneg (q.a0 - q.a1), sq_nonneg (q.a0 + q.a1),
      sq_nonneg q.a0, sq_nonneg q.a1, sq_nonneg q.a2, sq_nonneg q.a3]

/-- Raw quaternion product with the convention of `SU2.mul` (which matches `toMat2`; it is the
OPPOSITE of the Hamilton product). -/
def qmul (p q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3,
    p 0 * q 1 + p 1 * q 0 - p 2 * q 3 + p 3 * q 2,
    p 0 * q 2 + p 2 * q 0 - p 3 * q 1 + p 1 * q 3,
    p 0 * q 3 + p 3 * q 0 - p 1 * q 2 + p 2 * q 1]

theorem toVec4_mul (p q : SU2) : SU2.toVec4 (SU2.mul p q) = qmul p.toVec4 q.toVec4 := by
  funext i; fin_cases i <;> simp [SU2.toVec4, SU2.mul, qmul]

/-- **Convention check (kernel-checked, not asserted).** Under `SU2.mul`, conjugation of a pure
quaternion `(0, v)` by `U` acts by `adMat (U⁻¹) = (adMat U)ᵀ`:
`U · (0,v) · U⁻¹ = (0, adMat(U⁻¹) v)`.  So the adjoint transporter of a link `U` under the
`SU2.mul` convention is `adT U = adMat ∘ inv ∘ U`, used in the bridge objects below. -/
theorem conj_pure (U : SU2) (v : Fin 3 → ℝ) :
    qmul (qmul U.toVec4 ![0, v 0, v 1, v 2]) (SU2.inv U).toVec4 =
      ![0, (adMat (SU2.inv U)).mulVec v 0, (adMat (SU2.inv U)).mulVec v 1,
        (adMat (SU2.inv U)).mulVec v 2] := by
  funext i; fin_cases i <;>
    simp [qmul, SU2.toVec4, SU2.inv, adMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem adMat_inv (q : SU2) : adMat (SU2.inv q) = (adMat q)ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [adMat, SU2.inv, Matrix.transpose_apply] <;> ring

theorem chord_inv (q : SU2) : chord (SU2.inv q) = chord q := rfl

/-! ## 2. Covariant difference operator and the background operator -/

variable {d s N : ℕ} [NeZero s] [NeZero N]

/-- Adjoint-valued scalar fields are indexed by `(site, colour)`. -/
abbrev AdjSite (d s N : ℕ) := Site d s N × Fin 3
/-- Adjoint-valued 1-forms (and covariant differences) are indexed by `(link, colour)`. -/
abbrev AdjLink (d s N : ℕ) := Link d s N × Fin 3

/-- Covariant forward difference `(D_U f)(x,i) = R(x,i) f(x+e_i) − f(x)` as a matrix. -/
noncomputable def covDiff (R : Link d s N → Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (AdjLink d s N) (AdjSite d s N) ℝ := fun r p =>
  (if p.1 = r.1.1 + unitVec r.1.2 then R r.1 r.2 p.2 else 0) -
    (if p = (r.1.1, r.2) then 1 else 0)

theorem covDiff_mulVec (R : Link d s N → Matrix (Fin 3) (Fin 3) ℝ) (f : AdjSite d s N → ℝ)
    (r : AdjLink d s N) :
    (covDiff R).mulVec f r =
      ∑ β : Fin 3, R r.1 r.2 β * f (r.1.1 + unitVec r.1.2, β) - f (r.1.1, r.2) := by
  simp only [Matrix.mulVec, dotProduct, covDiff, sub_mul, Finset.sum_sub_distrib, ite_mul,
    zero_mul, one_mul]
  congr 1
  · rw [Fintype.sum_prod_type]
    simp
  · simp

/-- The covariant Laplacian `−Δ_U = D_U* D_U` on adjoint scalars. -/
noncomputable def covLap (R : Link d s N → Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (AdjSite d s N) (AdjSite d s N) ℝ :=
  (covDiff R)ᵀ * covDiff R

theorem gram_quadForm {ι κ : Type*} [Fintype ι] [Fintype κ] (D : Matrix κ ι ℝ) (f : ι → ℝ) :
    ∑ x, f x * (Dᵀ * D).mulVec f x = ∑ r, (D.mulVec f r) ^ 2 := by
  have := Matrix.dotProduct_mulVec f Dᵀ (D.mulVec f)
  rw [Matrix.vecMul_transpose] at this
  rw [← Matrix.mulVec_mulVec]
  simp only [dotProduct] at this
  rw [this]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem covLap_quadForm (R : Link d s N → Matrix (Fin 3) (Fin 3) ℝ) (f : AdjSite d s N → ℝ) :
    ∑ p, f p * (covLap R).mulVec f p = ∑ r, ((covDiff R).mulVec f r) ^ 2 :=
  gram_quadForm _ f

/-- Componentwise (colour-diagonal) `Q*Q` on adjoint scalars. -/
noncomputable def QtQc : Matrix (AdjSite d s N) (AdjSite d s N) ℝ := fun p q =>
  if p.2 = q.2 then QtQ (d := d) (L := s) (N := N) p.1 q.1 else 0

theorem QtQc_quadForm (f : AdjSite d s N → ℝ) :
    ∑ p, f p * (QtQc (d := d) (s := s) (N := N)).mulVec f p =
      ∑ α : Fin 3, ∑ y, ((blockAvg (d := d) (L := s) (N := N)).mulVec (fun x => f (x, α)) y) ^ 2 := by
  have hmv : ∀ x α, (QtQc (d := d) (s := s) (N := N)).mulVec f (x, α) =
      (QtQ (d := d) (L := s) (N := N)).mulVec (fun y => f (y, α)) x := by
    intro x α
    simp only [Matrix.mulVec, dotProduct, QtQc, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_eq_single α]
    · simp
    · intro β hβ; simp [Ne.symm hβ]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp_rw [hmv]
  exact blockAvg_quadForm (fun x => f (x, α))

/-- **The background-field fluctuation operator at one scale, in block units:**
`H_s^U(a) = s² (−Δ_U) + a s^d Q*Q` on adjoint scalars over `(ℤ/sNℤ)^d`. -/
noncomputable def bgOp (R : Link d s N → Matrix (Fin 3) (Fin 3) ℝ) (a : ℝ) :
    Matrix (AdjSite d s N) (AdjSite d s N) ℝ :=
  ((s : ℝ) ^ 2) • covLap R + (a * (s : ℝ) ^ d) • QtQc (d := d) (s := s) (N := N)

theorem bgOp_quadForm (R : Link d s N → Matrix (Fin 3) (Fin 3) ℝ) (a : ℝ)
    (f : AdjSite d s N → ℝ) :
    ∑ p, f p * (bgOp R a).mulVec f p =
      (s : ℝ) ^ 2 * ∑ r, ((covDiff R).mulVec f r) ^ 2 +
        a * (s : ℝ) ^ d *
          ∑ α : Fin 3, ∑ y, ((blockAvg (d := d) (L := s) (N := N)).mulVec (fun x => f (x, α)) y) ^ 2 := by
  rw [← covLap_quadForm, ← QtQc_quadForm, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [bgOp, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-! ## 3. Small-field coercivity by perturbation of Stage 2 -/

theorem sq_add_ge (a b : ℝ) {t : ℝ} (ht : 0 < t) : (1 - t) * a ^ 2 - b ^ 2 / t ≤ (a + b) ^ 2 := by
  have e : (a + b) ^ 2 - ((1 - t) * a ^ 2 - b ^ 2 / t) = (t * a + b) ^ 2 / t + b ^ 2 := by
    field_simp; ring
  have : 0 ≤ (t * a + b) ^ 2 / t + b ^ 2 := by positivity
  linarith

theorem mulVec_sq_le {κ : Type*} [Fintype κ] (E : Matrix κ κ ℝ) (w : κ → ℝ) :
    ∑ α, (E.mulVec w α) ^ 2 ≤ (∑ α, ∑ β, E α β ^ 2) * ∑ β, w β ^ 2 := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun α _ => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- Pointwise perturbation: `‖R w − u‖² ≥ (1−t)‖w − u‖² − (κ/t)‖w‖²` if `‖R − 1‖²_F ≤ κ`. -/
theorem transport_sq_ge (R : Matrix (Fin 3) (Fin 3) ℝ) (u w : Fin 3 → ℝ) {t κ : ℝ} (ht : 0 < t)
    (hR : ∑ α : Fin 3, ∑ β : Fin 3, (R - 1) α β ^ 2 ≤ κ) :
    (1 - t) * ∑ α, (w α - u α) ^ 2 - κ / t * ∑ β, w β ^ 2 ≤
      ∑ α, (∑ β, R α β * w β - u α) ^ 2 := by
  have hsplit : ∀ α, ∑ β, R α β * w β - u α = (w α - u α) + (R - 1).mulVec w α := by
    intro α
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  simp_rw [hsplit]
  have h1 : ∀ α, (1 - t) * (w α - u α) ^ 2 - ((R - 1).mulVec w α) ^ 2 / t ≤
      ((w α - u α) + (R - 1).mulVec w α) ^ 2 := fun α => sq_add_ge _ _ ht
  have h2 := mulVec_sq_le (R - 1) w
  have hw : 0 ≤ ∑ β, w β ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 : ∑ α, ((R - 1).mulVec w α) ^ 2 / t ≤ κ / t * ∑ β, w β ^ 2 := by
    rw [← Finset.sum_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_right hR hw)) ht.le
  calc (1 - t) * ∑ α, (w α - u α) ^ 2 - κ / t * ∑ β, w β ^ 2
      ≤ (1 - t) * ∑ α, (w α - u α) ^ 2 - ∑ α, ((R - 1).mulVec w α) ^ 2 / t := by linarith
    _ = ∑ α, ((1 - t) * (w α - u α) ^ 2 - ((R - 1).mulVec w α) ^ 2 / t) := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun α _ => h1 α

/-- `‖f‖² = ∑_α ‖f(·,α)‖²`. -/
theorem adj_norm_sq (f : AdjSite d s N → ℝ) :
    ∑ p, f p ^ 2 = ∑ α : Fin 3, ∑ x, f (x, α) ^ 2 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- **Covariant Dirichlet form vs free Dirichlet form.** If every transporter satisfies
`‖R_ℓ − 1‖²_F ≤ κ`, then for every `t > 0`:
`‖D_U f‖² ≥ (1−t) ∑_α ⟨f_α, −Δ f_α⟩ − (d κ / t) ‖f‖²`. -/
theorem covDirichlet_ge (R : Link d s N → Matrix (Fin 3) (Fin 3) ℝ) {t κ : ℝ} (ht : 0 < t)
    (hR : ∀ ℓ, ∑ α : Fin 3, ∑ β : Fin 3, (R ℓ - 1) α β ^ 2 ≤ κ) (f : AdjSite d s N → ℝ) :
    (1 - t) * ∑ α : Fin 3, dirichlet (fun x => f (x, α)) - d * κ / t * ∑ p, f p ^ 2 ≤
      ∑ r, ((covDiff R).mulVec f r) ^ 2 := by
  have hrhs : ∑ r, ((covDiff R).mulVec f r) ^ 2 = ∑ x : Site d s N, ∑ i : Fin d, ∑ α : Fin 3,
      (∑ β : Fin 3, R (x, i) α β * f (x + unitVec i, β) - f (x, α)) ^ 2 := by
    simp_rw [covDiff_mulVec]
    simp only [Fintype.sum_prod_type]
  rw [hrhs]
  have hpt : ∀ x : Site d s N, ∀ i : Fin d,
      (1 - t) * ∑ α : Fin 3, (f (x + unitVec i, α) - f (x, α)) ^ 2 -
          κ / t * ∑ β : Fin 3, f (x + unitVec i, β) ^ 2 ≤
        ∑ α : Fin 3, (∑ β : Fin 3, R (x, i) α β * f (x + unitVec i, β) - f (x, α)) ^ 2 :=
    fun x i => transport_sq_ge (R (x, i)) (fun α => f (x, α)) (fun β => f (x + unitVec i, β))
      ht (hR (x, i))
  have hshift : ∑ x : Site d s N, ∑ i : Fin d, ∑ β : Fin 3, f (x + unitVec i, β) ^ 2 =
      d * ∑ p, f p ^ 2 := by
    rw [Finset.sum_comm]
    have : ∀ i : Fin d, ∑ x : Site d s N, ∑ β : Fin 3, f (x + unitVec i, β) ^ 2 =
        ∑ p, f p ^ 2 := by
      intro i
      rw [sum_add_shift (fun x => ∑ β : Fin 3, f (x, β) ^ 2) (unitVec i), Fintype.sum_prod_type]
    simp_rw [this]
    simp
  have hdir : ∑ α : Fin 3, dirichlet (fun x => f (x, α)) =
      ∑ x : Site d s N, ∑ i : Fin d, ∑ α : Fin 3, (f (x + unitVec i, α) - f (x, α)) ^ 2 := by
    unfold dirichlet
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
  calc (1 - t) * ∑ α : Fin 3, dirichlet (fun x => f (x, α)) - d * κ / t * ∑ p, f p ^ 2
      = ∑ x : Site d s N, ∑ i : Fin d, ((1 - t) * ∑ α : Fin 3, (f (x + unitVec i, α) - f (x, α)) ^ 2 -
          κ / t * ∑ β : Fin 3, f (x + unitVec i, β) ^ 2) := by
        have e : d * κ / t * ∑ p, f p ^ 2 = κ / t * (d * ∑ p, f p ^ 2) := by ring
        rw [hdir, e, ← hshift]
        simp only [Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => hpt x i

/-- **Small-field coercivity, general form.** If `‖R_ℓ − 1‖²_F ≤ κ` for every link and
`0 < t ≤ 1`, then `((1−t) min(1,a) − s² d κ / t) ‖f‖² ≤ ⟨f, H_s^U(a) f⟩`. -/
theorem bgOp_coercive_gen (R : Link d s N → Matrix (Fin 3) (Fin 3) ℝ) {a t κ : ℝ} (ha : 0 < a)
    (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hR : ∀ ℓ, ∑ α : Fin 3, ∑ β : Fin 3, (R ℓ - 1) α β ^ 2 ≤ κ) (f : AdjSite d s N → ℝ) :
    ((1 - t) * min 1 a - (s : ℝ) ^ 2 * d * κ / t) * ∑ p, f p ^ 2 ≤
      ∑ p, f p * (bgOp R a).mulVec f p := by
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  rw [bgOp_quadForm]
  have hcov := covDirichlet_ge R ht0 hR f
  set Qs := ∑ α : Fin 3, ∑ y, ((blockAvg (d := d) (L := s) (N := N)).mulVec (fun x => f (x, α)) y) ^ 2
  set Ds := ∑ α : Fin 3, dirichlet (fun x => f (x, α))
  have hfree : min 1 a * ∑ p, f p ^ 2 ≤ (s : ℝ) ^ 2 * Ds + a * (s : ℝ) ^ d * Qs := by
    rw [adj_norm_sq, Finset.mul_sum]
    have e : (s : ℝ) ^ 2 * Ds + a * (s : ℝ) ^ d * Qs = ∑ α : Fin 3, ((s : ℝ) ^ 2 *
        dirichlet (fun x => f (x, α)) + a * (s : ℝ) ^ d *
          ∑ y, ((blockAvg (d := d) (L := s) (N := N)).mulVec (fun x => f (x, α)) y) ^ 2) := by
      simp only [Ds, Qs]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [e]
    refine Finset.sum_le_sum fun α _ => ?_
    have := rgOp_coercive (d := d) (s := s) (N := N) ha (fun x => f (x, α))
    rw [rgOp_quadForm] at this
    linarith
  have hQ : 0 ≤ Qs := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD : 0 ≤ Ds := Finset.sum_nonneg fun _ _ => dirichlet_nonneg _
  have hF : 0 ≤ ∑ p, f p ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1t : 0 ≤ 1 - t := by linarith
  have hs2 : 0 ≤ (s : ℝ) ^ 2 := by positivity
  have hasd : 0 ≤ a * (s : ℝ) ^ d * Qs := by positivity
  have e1 : (s : ℝ) ^ 2 * ((1 - t) * Ds - d * κ / t * ∑ p, f p ^ 2) ≤
      (s : ℝ) ^ 2 * ∑ r, ((covDiff R).mulVec f r) ^ 2 := mul_le_mul_of_nonneg_left hcov hs2
  have e2 : (1 - t) * (min 1 a * ∑ p, f p ^ 2) ≤ (1 - t) * ((s : ℝ) ^ 2 * Ds + a * (s : ℝ) ^ d * Qs) :=
    mul_le_mul_of_nonneg_left hfree h1t
  have e3 : (1 - t) * (a * (s : ℝ) ^ d * Qs) ≤ a * (s : ℝ) ^ d * Qs := by nlinarith
  have e4 : ((1 - t) * min 1 a - (s : ℝ) ^ 2 * d * κ / t) * ∑ p, f p ^ 2 =
      (1 - t) * (min 1 a * ∑ p, f p ^ 2) - (s : ℝ) ^ 2 * (d * κ / t * ∑ p, f p ^ 2) := by ring
  rw [e4]
  nlinarith

/-- Small links of the actual background: `‖U_ℓ − 1‖_{ℝ⁴} ≤ ε / s` on every link, i.e.
`chord(U_ℓ) ≤ (ε/s)²` (fine-lattice deviation `ε/s`, block-unit deviation `ε`). -/
def SmallLinks (U : Link d s N → SU2) (ε : ℝ) : Prop :=
  ∀ ℓ, chord (U ℓ) ≤ (ε / s) ^ 2

omit [NeZero s] [NeZero N] in
theorem smallLinks_inv {U : Link d s N → SU2} {ε : ℝ} (hU : SmallLinks U ε) :
    SmallLinks (fun ℓ => SU2.inv (U ℓ)) ε := fun ℓ => by
  show chord (SU2.inv (U ℓ)) ≤ _; rw [chord_inv]; exact hU ℓ

/-- **Adjoint transporters in the `SU2.mul` convention**: `adT U ℓ = adMat (U_ℓ⁻¹) = (adMat U_ℓ)ᵀ`
(`conj_pure`, `adMat_inv`).  Used by the bridge objects (`condLogDensity`, `refCov`, `halfQF`).
The operator theorems of §§2–5 hold for any transporters with the stated bounds, in particular
for both `adMat ∘ U` and `adT U`. -/
def adT (U : Link d s N → SU2) : Link d s N → Matrix (Fin 3) (Fin 3) ℝ :=
  fun ℓ => adMat (SU2.inv (U ℓ))

/-- The explicit small-field coercivity constant `c₀ − C ε` with `c₀ = min(1,a)`,
`C = min(1,a) + 8d`. -/
noncomputable def bgCoerc (d : ℕ) (a ε : ℝ) : ℝ := min 1 a - (min 1 a + 8 * d) * ε

/-- **Small-field coercivity on the actual `SU(2)` background (block units).** -/
theorem bgOp_coercive (U : Link d s N → SU2) {a ε : ℝ} (ha : 0 < a) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hU : SmallLinks U ε) (f : AdjSite d s N → ℝ) :
    bgCoerc d a ε * ∑ p, f p ^ 2 ≤ ∑ p, f p * (bgOp (fun ℓ => adMat (U ℓ)) a).mulVec f p := by
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have hR : ∀ ℓ, ∑ α : Fin 3, ∑ β : Fin 3, (adMat (U ℓ) - 1) α β ^ 2 ≤ 8 * (ε / s) ^ 2 :=
    fun ℓ => (adMat_frob_le (U ℓ)).trans (by linarith [hU ℓ])
  have := bgOp_coercive_gen (fun ℓ => adMat (U ℓ)) ha hε0 hε1 hR f
  convert this using 2
  unfold bgCoerc
  field_simp
  ring

/-! ## 4. Decay of the background propagator (`sym_combes_thomas`) -/

/-- Generic second-order hopping bound for a Gram matrix `DᵀD` with local rows. -/
theorem gram_hopping {ι κ : Type*} [Fintype ι] [Fintype κ] (D : Matrix κ ι ℝ)
    (w : ι → ι → ℝ) {W Rr Cc : ℝ} (hw0 : ∀ p q, 0 ≤ w p q) (hW : 0 ≤ W) (hRr : 0 ≤ Rr)
    (hloc : ∀ r p q, D r p ≠ 0 → D r q ≠ 0 → w p q ≤ W)
    (hrow : ∀ r, ∑ q, |D r q| ≤ Rr) (hcol : ∀ p, ∑ r, |D r p| ≤ Cc) (p : ι) :
    ∑ q, |(Dᵀ * D) p q| * w p q ≤ Cc * Rr * W := by
  have habs : ∀ q, |(Dᵀ * D) p q| ≤ ∑ r, |D r p| * |D r q| := by
    intro q
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.transpose_apply, abs_mul]
  have hpt : ∀ q r, |D r p| * |D r q| * w p q ≤ |D r p| * |D r q| * W := by
    intro q r
    by_cases h1 : D r p = 0
    · simp [h1]
    by_cases h2 : D r q = 0
    · simp [h2]
    exact mul_le_mul_of_nonneg_left (hloc r p q h1 h2) (by positivity)
  calc ∑ q, |(Dᵀ * D) p q| * w p q
      ≤ ∑ q, (∑ r, |D r p| * |D r q|) * w p q :=
        Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (habs q) (hw0 p q)
    _ = ∑ r, ∑ q, |D r p| * |D r q| * w p q := by
        simp only [Finset.sum_mul]; rw [Finset.sum_comm]
    _ ≤ ∑ r, ∑ q, |D r p| * |D r q| * W :=
        Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun q _ => hpt q r
    _ = W * ∑ r, |D r p| * ∑ q, |D r q| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by ring
    _ ≤ W * ∑ r, |D r p| * Rr :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ =>
          mul_le_mul_of_nonneg_left (hrow r) (abs_nonneg _)) hW
    _ = W * Rr * ∑ r, |D r p| := by rw [← Finset.sum_mul]; ring
    _ ≤ W * Rr * Cc := mul_le_mul_of_nonneg_left (hcol p) (mul_nonneg hW hRr)
    _ = Cc * Rr * W := by ring

omit [NeZero s] [NeZero N] in
theorem covDiff_abs_le (R : Link d s N → Matrix (Fin 3) (Fin 3) ℝ)
    (hR : ∀ ℓ α β, |R ℓ α β| ≤ 1) (r : AdjLink d s N) (p : AdjSite d s N) :
    |covDiff R r p| ≤ (if p.1 = r.1.1 + unitVec r.1.2 then 1 else 0) +
      (if p = (r.1.1, r.2) then 1 else 0) := by
  unfold covDiff
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · split_ifs
    · exact hR _ _ _
    · simp
  · split_ifs <;> simp

omit [NeZero s] [NeZero N] in
theorem covDiff_ne_zero (R : Link d s N → Matrix (Fin 3) (Fin 3) ℝ) (r : AdjLink d s N)
    (p : AdjSite d s N) (h : covDiff R r p ≠ 0) :
    p.1 = r.1.1 + unitVec r.1.2 ∨ p.1 = r.1.1 := by
  unfold covDiff at h
  by_cases h1 : p.1 = r.1.1 + unitVec r.1.2
  · exact Or.inl h1
  by_cases h2 : p = (r.1.1, r.2)
  · exact Or.inr (by rw [h2])
  simp [h1, h2] at h

theorem covDiff_row (R : Link d s N → Matrix (Fin 3) (Fin 3) ℝ)
    (hR : ∀ ℓ α β, |R ℓ α β| ≤ 1) (r : AdjLink d s N) :
    ∑ p, |covDiff R r p| ≤ 4 := by
  refine (Finset.sum_le_sum fun p _ => covDiff_abs_le R hR r p).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Fintype.sum_prod_type]
  have h1 : ∑ y : Site d s N, ∑ β : Fin 3,
      (if (y, β).1 = r.1.1 + unitVec r.1.2 then (1 : ℝ) else 0) = 3 := by
    rw [Finset.sum_comm]; simp
  have h2 : ∑ p : AdjSite d s N, (if p = (r.1.1, r.2) then (1 : ℝ) else 0) = 1 := by simp
  rw [h1, h2]; norm_num

theorem covDiff_col (R : Link d s N → Matrix (Fin 3) (Fin 3) ℝ)
    (hR : ∀ ℓ α β, |R ℓ α β| ≤ 1) (p : AdjSite d s N) :
    ∑ r, |covDiff R r p| ≤ 4 * d := by
  refine (Finset.sum_le_sum fun r _ => covDiff_abs_le R hR r p).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib]
  simp only [Fintype.sum_prod_type]
  have e1 : ∀ i : Fin d, ∀ x : Site d s N,
      (p.1 = x + unitVec i) ↔ (x = p.1 - unitVec i) :=
    fun i x => ⟨fun h => by rw [h]; abel, fun h => by rw [h]; abel⟩
  have e2 : ∀ x : Site d s N, ∀ α : Fin 3, (p = (x, α)) ↔ (x = p.1 ∧ α = p.2) :=
    fun x α => ⟨fun h => by subst h; simp, fun h => by rw [h.1, h.2]⟩
  simp only [e1, e2]
  rw [Finset.sum_comm (f := fun x i => ∑ α : Fin 3, if x = p.1 - unitVec i then (1 : ℝ) else 0)]
  rw [Finset.sum_comm (f := fun x i => ∑ α : Fin 3, if x = p.1 ∧ α = p.2 then (1 : ℝ) else 0)]
  simp [ite_and]
  ring

theorem tdist_le_one_of_covDiff (R : Link d s N → Matrix (Fin 3) (Fin 3) ℝ) (r : AdjLink d s N)
    (p q : AdjSite d s N) (hp : covDiff R r p ≠ 0) (hq : covDiff R r q ≠ 0) :
    tdist p.1 q.1 ≤ 1 := by
  rcases covDiff_ne_zero R r p hp with h1 | h1 <;>
    rcases covDiff_ne_zero R r q hq with h2 | h2 <;> rw [h1, h2]
  · rw [tdist_self]; norm_num
  · rw [tdist_comm]; exact tdist_add_unitVec_le _ _
  · exact tdist_add_unitVec_le _ _
  · rw [tdist_self]; norm_num

theorem QtQ_hop {η : ℝ} (hη : 0 ≤ η) (x : Site d s N) :
    ∑ y, QtQ (d := d) (L := s) (N := N) x y * (Real.cosh (η * (tdist x y / s)) - 1) ≤
      1 / (s : ℝ) ^ d * (Real.cosh (η * d) - 1) := by
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have hpt : ∀ y, QtQ (d := d) (L := s) (N := N) x y * (Real.cosh (η * (tdist x y / s)) - 1) ≤
      QtQ (d := d) (L := s) (N := N) x y * (Real.cosh (η * d) - 1) := by
    intro y
    by_cases hb : blk y = blk x
    · have h1 := tdist_le_of_blk_eq x y hb
      have : tdist x y / s ≤ d := by rw [div_le_iff₀ hs]; linarith
      have := cosh_mono (by have := tdist_nonneg x y; positivity)
        (mul_le_mul_of_nonneg_left this hη)
      have : 0 ≤ QtQ (d := d) (L := s) (N := N) x y := QtQ_nonneg x y
      gcongr
    · have : QtQ (d := d) (L := s) (N := N) x y = 0 := by simp only [QtQ_apply, if_neg hb]
      simp [this]
  have hsumQ : ∑ y, QtQ (d := d) (L := s) (N := N) x y = 1 / (s : ℝ) ^ d := by
    simp only [QtQ_apply]
    rw [sum_fiber_const]
    field_simp
  calc _ ≤ ∑ y, QtQ (d := d) (L := s) (N := N) x y * (Real.cosh (η * d) - 1) :=
        Finset.sum_le_sum fun y _ => hpt y
    _ = _ := by rw [← Finset.sum_mul, hsumQ]

theorem QtQc_hop {η : ℝ} (hη : 0 ≤ η) (p : AdjSite d s N) :
    ∑ q, QtQc (d := d) (s := s) (N := N) p q * (Real.cosh (η * (tdist p.1 q.1 / s)) - 1) ≤
      1 / (s : ℝ) ^ d * (Real.cosh (η * d) - 1) := by
  refine le_trans (le_of_eq ?_) (QtQ_hop hη p.1)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_eq_single p.2]
  · simp [QtQc]
  · intro β hβ; simp [QtQc, Ne.symm hβ]

theorem QtQc_nonneg (p q : AdjSite d s N) : 0 ≤ QtQc (d := d) (s := s) (N := N) p q := by
  unfold QtQc; split_ifs
  · exact QtQ_nonneg _ _
  · rfl

theorem QtQc_symm (p q : AdjSite d s N) :
    QtQc (d := d) (s := s) (N := N) p q = QtQc q p := by
  unfold QtQc
  rw [QtQ_apply, QtQ_apply]
  simp only [eq_comm (a := p.2), eq_comm (a := blk q.1)]

/-- **Second-order hopping bound for the background operator, uniform in `N` and `s`.** -/
theorem bgOp_hopping (R : Link d s N → Matrix (Fin 3) (Fin 3) ℝ)
    (hR : ∀ ℓ α β, |R ℓ α β| ≤ 1) {a η : ℝ} (ha : 0 < a) (hη : 0 ≤ η) (p : AdjSite d s N) :
    ∑ q, |bgOp R a p q| * (Real.cosh (η * (tdist p.1 q.1 / s)) - 1) ≤
      16 * d * (s : ℝ) ^ 2 * (Real.cosh (η / s) - 1) + a * (Real.cosh (η * d) - 1) := by
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  set w : AdjSite d s N → AdjSite d s N → ℝ :=
    fun p q => Real.cosh (η * (tdist p.1 q.1 / s)) - 1 with hw
  have hw0 : ∀ p q, 0 ≤ w p q := fun p q => by
    simp only [hw]; linarith [Real.one_le_cosh (η * (tdist p.1 q.1 / s))]
  have hW : 0 ≤ Real.cosh (η / s) - 1 := by linarith [Real.one_le_cosh (η / s)]
  have hloc : ∀ r p q, covDiff R r p ≠ 0 → covDiff R r q ≠ 0 →
      w p q ≤ Real.cosh (η / s) - 1 := by
    intro r p q hp hq
    have h1 := tdist_le_one_of_covDiff R r p q hp hq
    simp only [hw]
    have := cosh_mono (by have := tdist_nonneg p.1 q.1; positivity)
      (show η * (tdist p.1 q.1 / s) ≤ η / s by
        rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by nlinarith) hs.le)
    linarith
  have hgram := gram_hopping (covDiff R) w hw0 hW (by norm_num) hloc (covDiff_row R hR)
    (covDiff_col R hR) p
  have hQ := QtQc_hop (d := d) (s := s) (N := N) hη p
  have hpt : ∀ q, |bgOp R a p q| * w p q ≤
      (s : ℝ) ^ 2 * (|covLap R p q| * w p q) +
        a * (s : ℝ) ^ d * (QtQc (d := d) (s := s) (N := N) p q * w p q) := by
    intro q
    have habs : |bgOp R a p q| ≤ (s : ℝ) ^ 2 * |covLap R p q| +
        a * (s : ℝ) ^ d * QtQc (d := d) (s := s) (N := N) p q := by
      simp only [bgOp, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (s : ℝ) ^ 2),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ a * (s : ℝ) ^ d),
        abs_of_nonneg (QtQc_nonneg p q)]
    calc |bgOp R a p q| * w p q ≤ ((s : ℝ) ^ 2 * |covLap R p q| +
          a * (s : ℝ) ^ d * QtQc (d := d) (s := s) (N := N) p q) * w p q :=
          mul_le_mul_of_nonneg_right habs (hw0 p q)
      _ = _ := by ring
  calc ∑ q, |bgOp R a p q| * (Real.cosh (η * (tdist p.1 q.1 / s)) - 1)
      = ∑ q, |bgOp R a p q| * w p q := rfl
    _ ≤ ∑ q, ((s : ℝ) ^ 2 * (|covLap R p q| * w p q) +
          a * (s : ℝ) ^ d * (QtQc (d := d) (s := s) (N := N) p q * w p q)) :=
        Finset.sum_le_sum fun q _ => hpt q
    _ = (s : ℝ) ^ 2 * ∑ q, |covLap R p q| * w p q +
          a * (s : ℝ) ^ d * ∑ q, QtQc (d := d) (s := s) (N := N) p q * w p q := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ (s : ℝ) ^ 2 * (4 * d * 4 * (Real.cosh (η / s) - 1)) +
          a * (s : ℝ) ^ d * (1 / (s : ℝ) ^ d * (Real.cosh (η * d) - 1)) := by
        gcongr
        · exact hgram
    _ = 16 * d * (s : ℝ) ^ 2 * (Real.cosh (η / s) - 1) + a * (Real.cosh (η * d) - 1) := by
        field_simp; ring

/-- Hopping constant `K_U(d,a) = 16d + a d²` of the background operator. -/
noncomputable def bgHop (d : ℕ) (a : ℝ) : ℝ := 16 * d + a * (d : ℝ) ^ 2

/-- Decay rate `η_U(d,a,m) = min(1/d, √(m / (2 K_U)))`, independent of `N` and `s`. -/
noncomputable def bgRate (d : ℕ) (a m : ℝ) : ℝ := min (1 / (d : ℝ)) (Real.sqrt (m / (2 * bgHop d a)))

theorem bgRate_pos [NeZero d] {a m : ℝ} (ha : 0 < a) (hm : 0 < m) : 0 < bgRate d a m := by
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have hK : 0 < bgHop d a := by unfold bgHop; positivity
  unfold bgRate
  exact lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))

theorem bgRate_cond [NeZero d] {a m : ℝ} (ha : 0 < a) (hm : 0 < m) :
    16 * d * (s : ℝ) ^ 2 * (Real.cosh (bgRate d a m / s) - 1) +
        a * (Real.cosh (bgRate d a m * d) - 1) ≤ m / 2 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast NeZero.one_le
  have hs : (0 : ℝ) < s := by linarith
  have hK : 0 < bgHop d a := by unfold bgHop; positivity
  set η := bgRate d a m with hη
  have hη0 : 0 < η := bgRate_pos ha hm
  have hη1 : η ≤ 1 / d := min_le_left _ _
  have hη2 : η ≤ Real.sqrt (m / (2 * bgHop d a)) := min_le_right _ _
  have hηd : η * d ≤ 1 := by rw [le_div_iff₀ (by linarith)] at hη1; exact hη1
  have hηsq : η ^ 2 ≤ m / (2 * bgHop d a) := by
    have := pow_le_pow_left₀ hη0.le hη2 2
    rwa [Real.sq_sqrt (by positivity)] at this
  have hηs : η / s ≤ 1 := by rw [div_le_iff₀ hs]; nlinarith
  have h1 : Real.cosh (η / s) - 1 ≤ (η / s) ^ 2 :=
    cosh_sub_one_le_sq (by rw [abs_of_nonneg (by positivity)]; exact hηs)
  have h2 : Real.cosh (η * d) - 1 ≤ (η * d) ^ 2 :=
    cosh_sub_one_le_sq (by rw [abs_of_nonneg (by positivity)]; exact hηd)
  calc 16 * d * (s : ℝ) ^ 2 * (Real.cosh (η / s) - 1) + a * (Real.cosh (η * d) - 1)
      ≤ 16 * d * (s : ℝ) ^ 2 * (η / s) ^ 2 + a * (η * d) ^ 2 := by gcongr
    _ = bgHop d a * η ^ 2 := by unfold bgHop; field_simp
    _ ≤ bgHop d a * (m / (2 * bgHop d a)) := by gcongr
    _ = m / 2 := by field_simp

theorem covLap_symm (R : Link d s N → Matrix (Fin 3) (Fin 3) ℝ) (p q : AdjSite d s N) :
    covLap R p q = covLap R q p := by
  unfold covLap
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Matrix.transpose_apply]; ring

theorem bgOp_symm (R : Link d s N → Matrix (Fin 3) (Fin 3) ℝ) (a : ℝ) (p q : AdjSite d s N) :
    bgOp R a p q = bgOp R a q p := by
  simp only [bgOp, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, covLap_symm R p q,
    QtQc_symm p q]

/-- **Decay of the background propagator, general form.** For any transporters with entries
`|R_ℓ(α,β)| ≤ 1` and any `m > 0` with `m ‖f‖² ≤ ⟨f, H_s^U(a) f⟩`: `H_s^U(a)` is invertible and
`|H⁻¹(p,q)| ≤ (2/m) e^{−η_U |x_p − x_q|₁ / s}`, `η_U = bgRate d a m`, for every `N` and `s`. -/
theorem bgOp_decay_gen [NeZero d] (R : Link d s N → Matrix (Fin 3) (Fin 3) ℝ)
    (hR : ∀ ℓ α β, |R ℓ α β| ≤ 1) {a m : ℝ} (ha : 0 < a) (hm : 0 < m)
    (hcoer : ∀ f : AdjSite d s N → ℝ, m * ∑ p, f p ^ 2 ≤ ∑ p, f p * (bgOp R a).mulVec f p) :
    IsUnit (bgOp R a).det ∧ ∀ p q : AdjSite d s N, |(bgOp R a)⁻¹ p q| ≤
      (2 / m) * Real.exp (-(bgRate d a m * (tdist p.1 q.1 / s))) := by
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have := sym_combes_thomas (bgOp R a) (fun p q => tdist p.1 q.1 / s)
    (m := m) (δ := m / 2) (bgRate_pos ha hm).le (bgOp_symm R a) hcoer
    (fun p => by simp [tdist_self])
    (fun p q r => by
      rw [← sub_div, abs_div, abs_of_pos hs]
      exact div_le_div_of_nonneg_right (abs_tdist_sub_le p.1 q.1 r.1) hs.le)
    (fun p => le_trans (bgOp_hopping R hR ha (bgRate_pos ha hm).le p) (bgRate_cond ha hm))
    (by linarith)
  refine ⟨this.1, fun p q => le_trans (this.2 p q) (le_of_eq ?_)⟩
  have : m - m / 2 = m / 2 := by ring
  rw [this]; field_simp

/-- **Stage 3 headline (single scale, actual `SU(2)` background, block units).**
If every link of the background `U` satisfies `‖U_ℓ − 1‖ ≤ ε/s` with `0 < ε ≤ 1` and
`m = min(1,a) − (min(1,a) + 8d) ε > 0`, then for every number of blocks `N` and block side `s`
(uniformity in `s` is at fixed block-unit `ε`; the fine-link hypothesis `ε/s` tightens with `s`):
`m ‖f‖² ≤ ⟨f, H_s^U(a) f⟩`, `H_s^U(a)` is invertible, and
`|H_s^U(a)⁻¹(p,q)| ≤ (2/m) e^{−η_U(d,a,m) |x_p − x_q|₁ / s}`. -/
theorem balaban_stage3_background_propagator [NeZero d] (U : Link d s N → SU2) {a ε : ℝ}
    (ha : 0 < a) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hU : SmallLinks U ε) (hm : 0 < bgCoerc d a ε) :
    (∀ f : AdjSite d s N → ℝ, bgCoerc d a ε * ∑ p, f p ^ 2 ≤
        ∑ p, f p * (bgOp (fun ℓ => adMat (U ℓ)) a).mulVec f p) ∧
      IsUnit (bgOp (fun ℓ => adMat (U ℓ)) a).det ∧
      ∀ p q : AdjSite d s N, |(bgOp (fun ℓ => adMat (U ℓ)) a)⁻¹ p q| ≤
        (2 / bgCoerc d a ε) * Real.exp (-(bgRate d a (bgCoerc d a ε) * (tdist p.1 q.1 / s))) := by
  have hcoer := fun f => bgOp_coercive U ha hε0 hε1 hU f
  have hdec := bgOp_decay_gen (fun ℓ => adMat (U ℓ)) (fun ℓ => adMat_entry_le (U ℓ)) ha hm hcoer
  exact ⟨hcoer, hdec⟩

/-- Non-vacuity threshold: `bgCoerc d a ε > 0` iff `ε < min(1,a)/(min(1,a) + 8d)`; e.g. `ε ≤`
half of that gives `bgCoerc ≥ min(1,a)/2`. -/
theorem bgCoerc_ge_half {a ε : ℝ} (ha : 0 < a)
    (hε : ε ≤ min 1 a / (2 * (min 1 a + 8 * d))) : min 1 a / 2 ≤ bgCoerc d a ε := by
  have hm : 0 < min 1 a := lt_min one_pos ha
  have hC : 0 < min 1 a + 8 * d := by positivity
  unfold bgCoerc
  rw [le_div_iff₀ (by positivity)] at hε
  nlinarith

/-! ## 5. Adjoint-valued 1-forms: background Feynman-gauge operator -/

/-- Adjoint-valued 1-forms are indexed by `((x, μ), α)`, i.e. `(link, colour)`. -/
abbrev AdjForm (d s N : ℕ) := Link d s N × Fin 3

/-- The 1-form background operator: block-diagonal in the direction `μ`, each block being
`H_s^U(a)` acting on the adjoint field `A_μ`. At `U ≡ 1` its form is the Feynman-gauge form
(`oneFormOp_trivial_quadForm`); at `U ≠ 1` it omits the curvature commutator terms of
`D_U* D_U + D_U D_U*` (see `perturbed_decay`). -/
noncomputable def oneFormOp (R : Link d s N → Matrix (Fin 3) (Fin 3) ℝ) (a : ℝ) :
    Matrix (AdjForm d s N) (AdjForm d s N) ℝ := fun p q =>
  if p.1.2 = q.1.2 then bgOp R a (p.1.1, p.2) (q.1.1, q.2) else 0

theorem oneFormOp_mulVec (R : Link d s N → Matrix (Fin 3) (Fin 3) ℝ) (a : ℝ)
    (A : AdjForm d s N → ℝ) (x : Site d s N) (μ : Fin d) (α : Fin 3) :
    (oneFormOp R a).mulVec A ((x, μ), α) =
      (bgOp R a).mulVec (fun q => A ((q.1, μ), q.2)) (x, α) := by
  simp only [Matrix.mulVec, dotProduct, oneFormOp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_eq_single μ]
  · simp
  · intro ν hν; simp [Ne.symm hν]

theorem sum_adjForm (F : AdjForm d s N → ℝ) :
    ∑ p, F p = ∑ μ : Fin d, ∑ q : AdjSite d s N, F ((q.1, μ), q.2) := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]

theorem oneFormOp_quadForm (R : Link d s N → Matrix (Fin 3) (Fin 3) ℝ) (a : ℝ)
    (A : AdjForm d s N → ℝ) :
    ∑ p, A p * (oneFormOp R a).mulVec A p =
      ∑ μ : Fin d, ∑ q, A ((q.1, μ), q.2) *
        (bgOp R a).mulVec (fun q => A ((q.1, μ), q.2)) q := by
  rw [sum_adjForm]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun q _ => ?_
  rw [oneFormOp_mulVec]

theorem oneFormOp_coercive_gen (R : Link d s N → Matrix (Fin 3) (Fin 3) ℝ) {a m : ℝ}
    (hcoer : ∀ f : AdjSite d s N → ℝ, m * ∑ p, f p ^ 2 ≤ ∑ p, f p * (bgOp R a).mulVec f p)
    (A : AdjForm d s N → ℝ) :
    m * ∑ p, A p ^ 2 ≤ ∑ p, A p * (oneFormOp R a).mulVec A p := by
  rw [oneFormOp_quadForm, sum_adjForm, Finset.mul_sum]
  exact Finset.sum_le_sum fun μ _ => hcoer (fun q => A ((q.1, μ), q.2))

theorem oneFormOp_symm (R : Link d s N → Matrix (Fin 3) (Fin 3) ℝ) (a : ℝ)
    (p q : AdjForm d s N) : oneFormOp R a p q = oneFormOp R a q p := by
  simp only [oneFormOp, eq_comm (a := p.1.2), bgOp_symm R a (p.1.1, p.2)]

theorem oneFormOp_hopping (R : Link d s N → Matrix (Fin 3) (Fin 3) ℝ)
    (hR : ∀ ℓ α β, |R ℓ α β| ≤ 1) {a η : ℝ} (ha : 0 < a) (hη : 0 ≤ η) (p : AdjForm d s N) :
    ∑ q, |oneFormOp R a p q| * (Real.cosh (η * (tdist p.1.1 q.1.1 / s)) - 1) ≤
      16 * d * (s : ℝ) ^ 2 * (Real.cosh (η / s) - 1) + a * (Real.cosh (η * d) - 1) := by
  refine le_trans (le_of_eq ?_) (bgOp_hopping R hR ha hη (p.1.1, p.2))
  rw [sum_adjForm, Fintype.sum_eq_single p.1.2]
  · simp [oneFormOp]
  · intro ν hν
    refine Finset.sum_eq_zero fun q _ => ?_
    simp [oneFormOp, Ne.symm hν]

/-- **Decay of the 1-form background propagator** (same constants as `bgOp_decay_gen`). -/
theorem oneFormOp_decay_gen [NeZero d] (R : Link d s N → Matrix (Fin 3) (Fin 3) ℝ)
    (hR : ∀ ℓ α β, |R ℓ α β| ≤ 1) {a m : ℝ} (ha : 0 < a) (hm : 0 < m)
    (hcoer : ∀ f : AdjSite d s N → ℝ, m * ∑ p, f p ^ 2 ≤ ∑ p, f p * (bgOp R a).mulVec f p) :
    IsUnit (oneFormOp R a).det ∧ ∀ p q : AdjForm d s N, |(oneFormOp R a)⁻¹ p q| ≤
      (2 / m) * Real.exp (-(bgRate d a m * (tdist p.1.1 q.1.1 / s))) := by
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have := sym_combes_thomas (oneFormOp R a) (fun p q => tdist p.1.1 q.1.1 / s)
    (m := m) (δ := m / 2) (bgRate_pos ha hm).le (oneFormOp_symm R a)
    (oneFormOp_coercive_gen R hcoer)
    (fun p => by simp [tdist_self])
    (fun p q r => by
      rw [← sub_div, abs_div, abs_of_pos hs]
      exact div_le_div_of_nonneg_right (abs_tdist_sub_le p.1.1 q.1.1 r.1.1) hs.le)
    (fun p => le_trans (oneFormOp_hopping R hR ha (bgRate_pos ha hm).le p) (bgRate_cond ha hm))
    (by linarith)
  refine ⟨this.1, fun p q => le_trans (this.2 p q) (le_of_eq ?_)⟩
  have : m - m / 2 = m / 2 := by ring
  rw [this]; field_simp

/-- **Trivial-background identification (gauge-fixing check).** At `U ≡ 1` the covariant
difference is the free one, and the 1-form operator's quadratic form is, colour by colour,
`s²(‖dA‖² + ‖δA‖²) + a s^d ∑_μ ‖Q A_μ‖²`: the Feynman-gauge form (`ξ = 1`, gauge-fixing term
`‖δA‖²`) of Stage 1. -/
theorem oneFormOp_trivial_quadForm (a : ℝ) (A : AdjForm d s N → ℝ) :
    ∑ p, A p * (oneFormOp (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) a).mulVec A p =
      ∑ α : Fin 3, ((s : ℝ) ^ 2 * feynmanForm (fun ℓ => A (ℓ, α)) +
        a * (s : ℝ) ^ d * ∑ μ : Fin d,
          ∑ y, ((blockAvg (d := d) (L := s) (N := N)).mulVec (fun x => A ((x, μ), α)) y) ^ 2) := by
  rw [oneFormOp_quadForm]
  simp_rw [bgOp_quadForm, covDiff_mulVec]
  have h1 : ∀ (g : Fin 3 → ℝ) (α : Fin 3), ∑ β : Fin 3, (1 : Matrix (Fin 3) (Fin 3) ℝ) α β * g β = g α := by
    intro g α; simp [Matrix.one_apply]
  simp_rw [h1]
  simp_rw [feynmanForm_eq_sum_dirichlet]
  unfold dirichlet
  simp only [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  · symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
  · rw [Finset.sum_comm]

/-- **Perturbation by a symmetric remainder `K`** (e.g. the curvature commutator terms of the
true background Hessian, or the Faddeev–Popov correction): if `H` is symmetric and `m`-coercive,
`|⟨f,Kf⟩| ≤ k ‖f‖²`, `K` symmetric, and the second-order hopping sums of `H` and `K` are at most
`δH`, `δK` with `δH + δK < m − k`, then `H + K` is invertible with
`|(H+K)⁻¹(x,y)| ≤ e^{−ηρ(x,y)} / (m − k − δH − δK)`. -/
theorem perturbed_decay {ι : Type*} [Fintype ι] [DecidableEq ι] (H K : Matrix ι ι ℝ)
    (ρ : ι → ι → ℝ) {m k δH δK η : ℝ} (hη : 0 ≤ η)
    (hHs : ∀ x y, H x y = H y x) (hKs : ∀ x y, K x y = K y x)
    (hcoer : ∀ f : ι → ℝ, m * ∑ x, f x ^ 2 ≤ ∑ x, f x * H.mulVec f x)
    (hK : ∀ f : ι → ℝ, |∑ x, f x * K.mulVec f x| ≤ k * ∑ x, f x ^ 2)
    (hρself : ∀ x, ρ x x = 0) (hρtri : ∀ x y z, |ρ x z - ρ y z| ≤ ρ x y)
    (hhopH : ∀ x, ∑ y, |H x y| * (Real.cosh (η * ρ x y) - 1) ≤ δH)
    (hhopK : ∀ x, ∑ y, |K x y| * (Real.cosh (η * ρ x y) - 1) ≤ δK)
    (hδ : δH + δK < m - k) :
    IsUnit (H + K).det ∧
      ∀ x y, |(H + K)⁻¹ x y| ≤ Real.exp (-(η * ρ x y)) / (m - k - (δH + δK)) := by
  refine sym_combes_thomas (H + K) ρ hη (fun x y => by simp [hHs x y, hKs x y]) ?_ hρself hρtri
    ?_ hδ
  · intro f
    have h1 := hcoer f
    have h2 := (abs_le.mp (hK f)).1
    have e : ∑ x, f x * (H + K).mulVec f x = ∑ x, f x * H.mulVec f x + ∑ x, f x * K.mulVec f x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [Matrix.add_mulVec]; ring
    rw [e]; nlinarith
  · intro x
    refine le_trans ?_ (add_le_add (hhopH x) (hhopK x))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    have hw : 0 ≤ Real.cosh (η * ρ x y) - 1 := by linarith [Real.one_le_cosh (η * ρ x y)]
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by simpa using abs_add_le (H x y) (K x y)) hw

/-! ## 6. The actual Wilson fluctuation density around the background (definitions) -/

/-- Gnomonic chart `ℝ³ → SU(2)`, `v ↦ (1, v)/√(1+|v|²)`: a diffeomorphism onto the open
hemisphere `{a0 > 0}`; to first order `(1, v)`. -/
noncomputable def chartQ (v : Fin 3 → ℝ) : SU2 where
  a0 := 1 / Real.sqrt (1 + ∑ α, v α ^ 2)
  a1 := v 0 / Real.sqrt (1 + ∑ α, v α ^ 2)
  a2 := v 1 / Real.sqrt (1 + ∑ α, v α ^ 2)
  a3 := v 2 / Real.sqrt (1 + ∑ α, v α ^ 2)
  norm_sq := by
    have hpos : 0 < 1 + ∑ α, v α ^ 2 := by positivity
    have hs := Real.sq_sqrt hpos.le
    have hne : Real.sqrt (1 + ∑ α, v α ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    rw [div_pow, div_pow, div_pow, div_pow, hs]
    field_simp
    simp [Fin.sum_univ_three]
    ring

theorem chartQ_zero : chartQ 0 = SU2.one := by
  ext <;> simp [chartQ, SU2.one]

/-- Plaquette holonomy of a torus configuration, `U_p = U(x,μ) U(x+e_μ,ν) U(x+e_ν,μ)⁻¹ U(x,ν)⁻¹`. -/
def plaqT (U : Link d s N → SU2) (x : Site d s N) (μ ν : Fin d) : SU2 :=
  SU2.mul (SU2.mul (SU2.mul (U (x, μ)) (U (x + unitVec μ, ν))) (SU2.inv (U (x + unitVec ν, μ))))
    (SU2.inv (U (x, ν)))

/-- Wilson action measured from its minimum, `∑_{x, μ<ν} (1 − ½ tr U_p) ≥ 0`. -/
noncomputable def wilsonDev (U : Link d s N → SU2) : ℝ :=
  ∑ x, ∑ μ : Fin d, ∑ ν : Fin d, if μ < ν then 1 - SU2.halfTr (plaqT U x μ ν) else 0

/-- Fine configuration from the background `U` and the fluctuation 1-form `A` (fine units):
`chart(g A_ℓ) · U_ℓ`.  LEFT multiplication places `A(x,μ)` at the start point `x` of the link,
matching `covDiff`/`covDiv`/`oneFormOp`, which treat `A(x,μ)` as an adjoint vector at `x`
transported from `x+e_μ` by the `SU2.mul` adjoint action `adT U (x,μ) = adMat(U(x,μ)⁻¹)` (`conj_pure`). -/
noncomputable def Ufine (U : Link d s N → SU2) (g : ℝ) (A : AdjForm d s N → ℝ) (ℓ : Link d s N) :
    SU2 :=
  SU2.mul (chartQ fun α => g * A (ℓ, α)) (U ℓ)

/-- Background-covariant divergence `(δ_U A)(x) = ∑_μ (A_μ(x) − R(x−e_μ,μ)ᵀ A_μ(x−e_μ))`
(the background Lorenz / Landau gauge function); at `R ≡ 1` it is Stage 1's `divergence`. -/
def covDiv (R : Link d s N → Matrix (Fin 3) (Fin 3) ℝ) (A : AdjForm d s N → ℝ)
    (q : AdjSite d s N) : ℝ :=
  ∑ μ : Fin d, (A ((q.1, μ), q.2) -
    ∑ β : Fin 3, R (q.1 - unitVec μ, μ) β q.2 * A ((q.1 - unitVec μ, μ), β))

/-- `∑_{μ,α} ‖Q A_{μ,α}‖²`. -/
noncomputable def blockSq (A : AdjForm d s N → ℝ) : ℝ :=
  ∑ μ : Fin d, ∑ α : Fin 3,
    ∑ y, ((blockAvg (d := d) (L := s) (N := N)).mulVec (fun x => A ((x, μ), α)) y) ^ 2

/-- Log-density of Haar measure in the gnomonic chart, `−2 ∑_ℓ log(1 + g²|A_ℓ|²)`
(Haar on `S³` in gnomonic coordinates is `∝ (1+|v|²)^{−2}`: [written], not kernel-checked). -/
noncomputable def logHaarJac (g : ℝ) (A : AdjForm d s N → ℝ) : ℝ :=
  -2 * ∑ ℓ : Link d s N, Real.log (1 + ∑ α : Fin 3, (g * A (ℓ, α)) ^ 2)

/-- **The conditional log-density of the actual Wilson measure in fluctuation coordinates**
(up to an additive constant), at background `U`, coupling `β` (`g = β^{−1/2}`), soft block
constraint `a`, block side `s`, as a function of the block-unit fluctuation `Ã` (fine field
`A = s Ã`):
`log ρ(Ã) = −β·wilsonDev(chart(gA)·U) − (b/2) ∑‖QA‖² − ½‖δ_U A‖² + logHaarJac`,
`b = a s^d / s²`.  The Faddeev–Popov log-determinant is PINNED TO ZERO (omitted): an earlier
version took it as a free parameter, which made the bridge satisfiable with `δ = 0` for every
`U, β, a` (choose it to cancel the rest).  So this is the `ξ = 1` gauge-averaged,
soft-constraint Wilson density WITHOUT the FP determinant; including a defined FP determinant
(on the complement of the gauge zero modes) is deferred.  The block constraint is the linear
componentwise one (Bałaban's non-linear averaging `Q(U)` is not formalised). -/
noncomputable def condLogDensity (U : Link d s N → SU2) (β a : ℝ)
    (At : AdjForm d s N → ℝ) : ℝ :=
  -β * wilsonDev (Ufine U (1 / Real.sqrt β) (fun p => (s : ℝ) * At p))
    - a * (s : ℝ) ^ d / (s : ℝ) ^ 2 / 2 * blockSq (fun p => (s : ℝ) * At p)
    - (1 / 2) * ∑ q, covDiv (adT U) (fun p => (s : ℝ) * At p) q ^ 2
    + logHaarJac (1 / Real.sqrt β) (fun p => (s : ℝ) * At p)

/-- The reference propagator `G_U = (H_s^U(a))⁻¹` on adjoint 1-forms. -/
noncomputable def refCov (U : Link d s N → SU2) (a : ℝ) :
    Matrix (AdjForm d s N) (AdjForm d s N) ℝ :=
  (oneFormOp (adT U) a)⁻¹

/-- **The reference Gaussian** `N(0, (−Δ_U + aQ*Q)⁻¹)` (block units) on fluctuation 1-forms. -/
noncomputable def refGauss (U : Link d s N → SU2) (a : ℝ) :
    Measure (EuclideanSpace ℝ (AdjForm d s N)) :=
  multivariateGaussian 0 (refCov U a)

/-- `½⟨Ã, H_s^U(a) Ã⟩`. -/
noncomputable def halfQF (U : Link d s N → SU2) (a : ℝ) (At : AdjForm d s N → ℝ) : ℝ :=
  (1 / 2) * ∑ p, At p * (oneFormOp (adT U) a).mulVec At p

/-- Bałaban-type small-field region in fluctuation coordinates: `|Ã(ℓ,α)| ≤ p` for all `(ℓ,α)`. -/
def smallField (p : ℝ) : Set (EuclideanSpace ℝ (AdjForm d s N)) :=
  {A | ∀ i, |A.ofLp i| ≤ p}

theorem smallField_measurable (p : ℝ) : MeasurableSet (smallField (d := d) (s := s) (N := N) p) := by
  have : smallField (d := d) (s := s) (N := N) p = ⋂ i, {A | |A.ofLp i| ≤ p} := by
    ext A; simp [smallField]
  rw [this]
  refine MeasurableSet.iInter fun i => measurableSet_le ?_ measurable_const
  exact (continuous_abs.comp ((EuclideanSpace.proj i).continuous)).measurable

theorem refCov_posSemidef (U : Link d s N → SU2) {a m : ℝ}
    (hcoer : ∀ f : AdjSite d s N → ℝ, m * ∑ p, f p ^ 2 ≤
      ∑ p, f p * (bgOp (adT U) a).mulVec f p) (hm : 0 ≤ m) :
    (refCov U a).PosSemidef := by
  refine Matrix.PosSemidef.inv ?_
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · show (oneFormOp (adT U) a)ᴴ = _
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    funext p q; exact oneFormOp_symm _ a q p
  · simp only [star_trivial, dotProduct]
    have h := oneFormOp_coercive_gen (adT U) hcoer x
    have : 0 ≤ m * ∑ p, x p ^ 2 := mul_nonneg hm (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith

/-- **Positive definiteness of the 1-form background operator** under the small-link hypothesis:
the guard `H_posDef` of `WilsonBackgroundBridge` is satisfiable in the intended regime. -/
theorem oneFormOp_posDef_of_smallLinks (U : Link d s N → SU2) {a ε : ℝ} (ha : 0 < a)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hU : SmallLinks U ε) (hm : 0 < bgCoerc d a ε) :
    (oneFormOp (adT U) a).PosDef := by
  have hcoer := fun f => bgOp_coercive (fun ℓ => SU2.inv (U ℓ)) ha hε0 hε1 (smallLinks_inv hU) f
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · show (oneFormOp (adT U) a)ᴴ = _
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    funext p q; exact oneFormOp_symm _ a q p
  · simp only [star_trivial, dotProduct]
    have h := oneFormOp_coercive_gen (adT U) hcoer x
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hx
    have hp2 : 0 < x p ^ 2 := by simpa using (sq_pos_of_ne_zero hp)
    have hsum : x p ^ 2 ≤ ∑ q, x q ^ 2 :=
      Finset.single_le_sum (f := fun q => x q ^ 2) (fun q _ => sq_nonneg _) (Finset.mem_univ p)
    have : 0 < bgCoerc d a ε * ∑ q, x q ^ 2 := mul_pos hm (by linarith)
    linarith

/-! ## 7. The bridge: generic Gaussian comparison and its consequences -/

section Generic

variable {X : Type*} [MeasurableSpace X]

theorem integrable_density (ν : Measure X) (w : X → ℝ) (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x)
    [IsProbabilityMeasure (ν.withDensity fun x => ENNReal.ofReal (w x))] :
    Integrable w ν := by
  refine ⟨hw.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hw0)]
  have h := measure_univ (μ := ν.withDensity fun x => ENNReal.ofReal (w x))
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  rw [h]; exact ENNReal.one_lt_top

theorem setIntegral_density (ν : Measure X) (w : X → ℝ) (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x)
    [IsProbabilityMeasure (ν.withDensity fun x => ENNReal.ofReal (w x))]
    {S : Set X} (hS : MeasurableSet S) :
    ((ν.withDensity fun x => ENNReal.ofReal (w x)) S).toReal = ∫ x in S, w x ∂ν := by
  rw [withDensity_apply _ hS, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_density ν w hw hw0).integrableOn (Filter.Eventually.of_forall hw0)]
  exact ENNReal.toReal_ofReal (setIntegral_nonneg hS fun x _ => hw0 x)

theorem integral_density (ν : Measure X) (w : X → ℝ) (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) (F : X → ℝ) :
    ∫ x, F x ∂(ν.withDensity fun x => ENNReal.ofReal (w x)) = ∫ x, w x * F x ∂ν := by
  rw [integral_withDensity_eq_integral_toReal_smul (f := fun x => ENNReal.ofReal (w x))
    (ENNReal.measurable_ofReal.comp hw)
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [ENNReal.toReal_ofReal (hw0 x)]

/-- **Total-variation comparison from a small-field likelihood-ratio bound.** -/
theorem expect_comparison (ν : Measure X) [IsProbabilityMeasure ν] (w : X → ℝ)
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    [IsProbabilityMeasure (ν.withDensity fun x => ENNReal.ofReal (w x))]
    {Ω : Set X} (hΩ : MeasurableSet Ω) {θ εμ εν K : ℝ} (hθ0 : 0 ≤ θ) (hK : 0 ≤ K)
    (hθ : ∀ x ∈ Ω, |w x - 1| ≤ θ)
    (hμc : ((ν.withDensity fun x => ENNReal.ofReal (w x)) Ωᶜ).toReal ≤ εμ)
    (hνc : (ν Ωᶜ).toReal ≤ εν)
    (F : X → ℝ) (hF : Measurable F) (hFK : ∀ x, |F x| ≤ K) :
    |∫ x, F x ∂(ν.withDensity fun x => ENNReal.ofReal (w x)) - ∫ x, F x ∂ν| ≤
      K * (θ + εμ + εν) := by
  have hwi := integrable_density ν w hw hw0
  have hFi : Integrable F ν :=
    (integrable_const K).mono' hF.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hFK x)
  have hwFi : Integrable (fun x => w x * F x) ν :=
    (hwi.const_mul K).mono' (hw.mul hF).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 x), mul_comm]
        exact mul_le_mul_of_nonneg_right (hFK x) (hw0 x))
  set g : X → ℝ := fun x => (w x - 1) * F x with hg
  have hgi : Integrable g ν := by
    have := hwFi.sub hFi
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [hg, Pi.sub_apply]; ring
  rw [integral_density ν w hw hw0, ← integral_sub hwFi hFi]
  have e : ∫ x, (w x * F x - F x) ∂ν = ∫ x, g x ∂ν :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only [hg]; ring)
  rw [e, ← integral_add_compl hΩ hgi]
  have hin : |∫ x in Ω, g x ∂ν| ≤ K * θ := by
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := ν) (s := Ω) (f := g) (C := K * θ)
      (measure_lt_top ν Ω) (fun x hx => by
        rw [Real.norm_eq_abs, hg, abs_mul, mul_comm]
        exact mul_le_mul (hFK x) (hθ x hx) (abs_nonneg _) hK)
    have h2 : (ν Ω).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := ν) (s := Ω))
    rw [Real.norm_eq_abs] at h1
    calc |∫ x in Ω, g x ∂ν| ≤ K * θ * (ν Ω).toReal := h1
      _ ≤ K * θ * 1 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hK hθ0)
      _ = K * θ := mul_one _
  have hout : |∫ x in Ωᶜ, g x ∂ν| ≤ K * (εμ + εν) := by
    have hbi : Integrable (fun x => K * (w x + 1)) (ν.restrict Ωᶜ) :=
      ((hwi.add (integrable_const 1)).const_mul K).integrableOn
    have h1 := norm_integral_le_of_norm_le (μ := ν.restrict Ωᶜ) (f := g) hbi
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, hg, abs_mul, mul_comm]
        refine mul_le_mul (hFK x) ?_ (abs_nonneg _) hK
        rw [abs_le]; constructor <;> linarith [hw0 x])
    rw [Real.norm_eq_abs] at h1
    have h2 : ∫ x in Ωᶜ, K * (w x + 1) ∂ν =
        K * (((ν.withDensity fun x => ENNReal.ofReal (w x)) Ωᶜ).toReal + (ν Ωᶜ).toReal) := by
      rw [integral_const_mul, integral_add hwi.integrableOn (integrable_const 1),
        setIntegral_density ν w hw hw0 hΩ.compl]
      simp [Measure.real]
    rw [h2] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (add_le_add hμc hνc) hK)
  calc |∫ x in Ω, g x ∂ν + ∫ x in Ωᶜ, g x ∂ν| ≤ |∫ x in Ω, g x ∂ν| + |∫ x in Ωᶜ, g x ∂ν| :=
        abs_add_le _ _
    _ ≤ K * θ + K * (εμ + εν) := add_le_add hin hout
    _ = K * (θ + εμ + εν) := by ring


end Generic

/-- **Generic Gaussian-comparison bridge.** A probability law `μ` (intended: the actual Wilson
conditional law) has density `w` relative to a reference law `ν` (intended: the Gaussian
`N(0, G_U)`); on a measurable small-field region `Ω` the density is `r·e^{−V}` with
`|V| ≤ δ` (quadratic approximation of the log-density, remainder `V`); and both laws give
`Ωᶜ` mass at most `ε` (large-field suppression). -/
structure GaussianComparisonBridge {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    (Ω : Set X) (δ ε : ℝ) where
  w : X → ℝ
  w_meas : Measurable w
  w_nonneg : ∀ x, 0 ≤ w x
  density : μ = ν.withDensity fun x => ENNReal.ofReal (w x)
  Ω_meas : MeasurableSet Ω
  r : ℝ
  V : X → ℝ
  small_field : ∀ x ∈ Ω, w x = r * Real.exp (-V x)
  quad_approx : ∀ x ∈ Ω, |V x| ≤ δ
  large_field_μ : (μ Ωᶜ).toReal ≤ ε
  large_field_ν : (ν Ωᶜ).toReal ≤ ε

/-- The likelihood-ratio deviation `θ(δ,ε) = e^{2δ}/(1−ε) − 1`. -/
noncomputable def bridgeTheta (δ ε : ℝ) : ℝ := Real.exp (2 * δ) / (1 - ε) - 1

/-- **Log-density bound ⇒ likelihood-ratio bound on the small-field region.** -/
theorem GaussianComparisonBridge.ratio_le {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {Ω : Set X} {δ ε : ℝ}
    (B : GaussianComparisonBridge μ ν Ω δ ε) (hε : ε < 1) :
    0 ≤ δ ∧ 0 ≤ ε ∧ ∀ x ∈ Ω, |B.w x - 1| ≤ bridgeTheta δ ε := by
  have hε0 : 0 ≤ ε := le_trans ENNReal.toReal_nonneg B.large_field_ν
  haveI : IsProbabilityMeasure (ν.withDensity fun x => ENNReal.ofReal (B.w x)) :=
    B.density ▸ inferInstance
  have hsplit : ∀ m : Measure X, IsProbabilityMeasure m → (m Ω).toReal + (m Ωᶜ).toReal = 1 := by
    intro m hm
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_add_measure_compl B.Ω_meas, measure_univ, ENNReal.toReal_one]
  have hνΩ : 1 - ε ≤ (ν Ω).toReal := by linarith [hsplit ν inferInstance, B.large_field_ν]
  have hμΩ : 1 - ε ≤ (μ Ω).toReal := by linarith [hsplit μ inferInstance, B.large_field_μ]
  have hνΩ1 : (ν Ω).toReal ≤ 1 := by linarith [hsplit ν inferInstance, (ENNReal.toReal_nonneg : 0 ≤ (ν Ωᶜ).toReal)]
  have hμΩ1 : (μ Ω).toReal ≤ 1 := by linarith [hsplit μ inferInstance, (ENNReal.toReal_nonneg : 0 ≤ (μ Ωᶜ).toReal)]
  have hpos : 0 < 1 - ε := by linarith
  -- Ω is non-empty
  obtain ⟨x0, hx0⟩ : Ω.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, measure_empty, ENNReal.toReal_zero] at hνΩ
    linarith
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) (B.quad_approx x0 hx0)
  have hr : 0 ≤ B.r := by
    have h1 := B.w_nonneg x0
    rw [B.small_field x0 hx0] at h1
    exact nonneg_of_mul_nonneg_left h1 (Real.exp_pos _)
  set E := Real.exp δ with hE
  have hEpos : 0 < E := Real.exp_pos δ
  have hwle : ∀ x ∈ Ω, B.w x ≤ B.r * E := by
    intro x hx
    rw [B.small_field x hx]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hr
    linarith [(abs_le.mp (B.quad_approx x hx)).1]
  have hwge : ∀ x ∈ Ω, B.r * Real.exp (-δ) ≤ B.w x := by
    intro x hx
    rw [B.small_field x hx]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hr
    linarith [(abs_le.mp (B.quad_approx x hx)).2]
  have hint : (μ Ω).toReal = ∫ x in Ω, B.w x ∂ν := by
    have := setIntegral_density ν B.w B.w_meas B.w_nonneg B.Ω_meas
    rw [← B.density] at this; exact this
  have hwi := integrable_density ν B.w B.w_meas B.w_nonneg
  have hup : ∫ x in Ω, B.w x ∂ν ≤ B.r * E * (ν Ω).toReal := by
    have := setIntegral_mono_on hwi.integrableOn (integrable_const (B.r * E)).integrableOn
      B.Ω_meas hwle
    rw [setIntegral_const, smul_eq_mul, Measure.real] at this
    linarith
  have hlo : B.r * Real.exp (-δ) * (ν Ω).toReal ≤ ∫ x in Ω, B.w x ∂ν := by
    have := setIntegral_mono_on (integrable_const (B.r * Real.exp (-δ))).integrableOn
      hwi.integrableOn B.Ω_meas hwge
    rw [setIntegral_const, smul_eq_mul, Measure.real] at this
    linarith
  have hEinv : Real.exp (-δ) = 1 / E := by rw [Real.exp_neg, hE, one_div]
  rw [hEinv] at hwge hlo
  -- bounds on r
  have hr1 : 1 - ε ≤ B.r * E := by nlinarith
  have hr2 : B.r * (1 - ε) ≤ E := by
    have h1 : B.r * (1 / E) * (1 - ε) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hνΩ (by positivity : 0 ≤ B.r * (1 / E))
      linarith
    have h2 : B.r * (1 / E) * (1 - ε) * E = B.r * (1 - ε) := by field_simp
    nlinarith
  set A := Real.exp (2 * δ) / (1 - ε) with hA
  have hE2 : Real.exp (2 * δ) = E * E := by rw [hE, ← Real.exp_add]; ring_nf
  have hA1 : 1 ≤ A := by
    rw [hA, le_div_iff₀ hpos, hE2]
    have : 1 ≤ E := Real.one_le_exp hδ
    nlinarith
  have hAeq : A * (1 - ε) = E * E := by rw [hA, hE2]; field_simp
  refine ⟨hδ, hε0, fun x hx => ?_⟩
  have hw1 : B.w x ≤ A := by
    have := hwle x hx
    have : B.r * E * (1 - ε) ≤ E * E := by nlinarith
    have : B.r * E ≤ A := by
      rw [hA, le_div_iff₀ hpos, hE2]; linarith
    linarith
  have hw2 : 1 ≤ B.w x * A := by
    have h1 := hwge x hx
    have h3 : (1 - ε) ≤ B.r * (1 / E) * (E * E) := by
      have : B.r * (1 / E) * (E * E) = B.r * E := by field_simp
      rw [this]; exact hr1
    have h4 : B.r * (1 / E) * (E * E) ≤ B.w x * (E * E) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h5 : B.w x * (E * E) = B.w x * A * (1 - ε) := by rw [← hAeq]; ring
    have : (1 - ε) * 1 ≤ (1 - ε) * (B.w x * A) := by nlinarith
    exact le_of_mul_le_mul_left this hpos
  unfold bridgeTheta
  rw [← hA, abs_le]
  have hA0 : 0 < A := by linarith
  constructor
  · nlinarith [sq_nonneg (A - 1)]
  · linarith

/-- **Expectation comparison from the bridge**: for every measurable observable `F` with
`|F| ≤ K`, `|E_μ F − E_ν F| ≤ K (θ(δ,ε) + 2ε)`. -/
theorem GaussianComparisonBridge.expect_le {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {Ω : Set X} {δ ε : ℝ}
    (B : GaussianComparisonBridge μ ν Ω δ ε) (hε : ε < 1) (F : X → ℝ) (hF : Measurable F)
    {K : ℝ} (hK : 0 ≤ K) (hFK : ∀ x, |F x| ≤ K) :
    |∫ x, F x ∂μ - ∫ x, F x ∂ν| ≤ K * (bridgeTheta δ ε + 2 * ε) := by
  obtain ⟨hδ, hε0, hθ⟩ := B.ratio_le hε
  haveI : IsProbabilityMeasure (ν.withDensity fun x => ENNReal.ofReal (B.w x)) :=
    B.density ▸ inferInstance
  have hθ0 : 0 ≤ bridgeTheta δ ε := by
    unfold bridgeTheta
    have hpos : 0 < 1 - ε := by linarith
    rw [sub_nonneg, le_div_iff₀ hpos, one_mul]
    have := Real.one_le_exp (by linarith : 0 ≤ 2 * δ)
    linarith
  have hμc := B.large_field_μ
  rw [B.density] at hμc ⊢
  have := expect_comparison ν B.w B.w_meas B.w_nonneg B.Ω_meas hθ0 hK hθ hμc B.large_field_ν F hF hFK
  linarith

/-- Non-vacuity of the generic shape: every law is `(0, ν(Ωᶜ))`-comparable to itself. -/
def GaussianComparisonBridge.refl {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] {Ω : Set X} (hΩ : MeasurableSet Ω) :
    GaussianComparisonBridge ν ν Ω 0 (ν Ωᶜ).toReal where
  w := fun _ => 1
  w_meas := measurable_const
  w_nonneg := fun _ => zero_le_one
  density := by simp
  Ω_meas := hΩ
  r := 1
  V := fun _ => 0
  small_field := fun _ _ => by simp
  quad_approx := fun _ _ => by simp
  large_field_μ := le_rfl
  large_field_ν := le_rfl

/-- **Disclosed trivial witness of the generic shape (box-only conditions carry no information).**
For any law `ν` and measurable `Ω` with `ν Ω ≠ 0`, the restriction of `ν` to `Ω`, renormalised,
satisfies the bridge conditions with `δ = 0`, `V = 0` and ZERO large-field mass.  So a bridge
that prescribes the density only on `Ω` (or leaves the remainder free) says nothing; this is
why `WilsonBackgroundBridge` pins the density on the whole chart domain and has no free
function. -/
noncomputable def GaussianComparisonBridge.boxWitness {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] {Ω : Set X} (hΩ : MeasurableSet Ω) :
    GaussianComparisonBridge
      (ν.withDensity fun x => ENNReal.ofReal (Ω.indicator (fun _ => 1 / (ν Ω).toReal) x))
      ν Ω 0 (ν Ωᶜ).toReal where
  w := fun x => Ω.indicator (fun _ => 1 / (ν Ω).toReal) x
  w_meas := measurable_const.indicator hΩ
  w_nonneg := fun x => Set.indicator_nonneg (fun _ _ => by positivity) x
  density := rfl
  Ω_meas := hΩ
  r := 1 / (ν Ω).toReal
  V := fun _ => 0
  small_field := fun x hx => by simp [Set.indicator_of_mem hx]
  quad_approx := fun _ _ => by simp
  large_field_μ := by
    have h0 : (ν.withDensity fun x => ENNReal.ofReal (Ω.indicator (fun _ => 1 / (ν Ω).toReal) x))
        Ωᶜ = 0 := by
      rw [withDensity_apply _ hΩ.compl]
      rw [setLIntegral_congr_fun hΩ.compl (g := fun _ => (0 : ENNReal))
        (fun x hx => by simp [Set.indicator_of_notMem hx])]
      simp
    rw [h0, ENNReal.toReal_zero]
    exact ENNReal.toReal_nonneg
  large_field_ν := le_rfl

/-- A polymer-local remainder has the obvious, volume-EXTENSIVE global bound: if
`V = ∑_{i ∈ I} V_i` with `|V_i| ≤ e_i` on `Ω`, then `|V| ≤ ∑ e_i` on `Ω`. -/
theorem quad_approx_of_local {X ι : Type*} (I : Finset ι) (Vs : ι → X → ℝ) (e : ι → ℝ)
    (Ω : Set X) (h : ∀ i ∈ I, ∀ x ∈ Ω, |Vs i x| ≤ e i) :
    ∀ x ∈ Ω, |∑ i ∈ I, Vs i x| ≤ ∑ i ∈ I, e i :=
  fun x hx => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => h i hi x hx)

/-! ## 8. The NAMED BRIDGE ESTIMATE on the actual lattice gauge field -/

/-- **`WilsonBackgroundBridge` — the named Stage 3 bridge estimate (a HYPOTHESIS).**

Setting: the torus `(ℤ/sNℤ)^d`, block side `s`; the actual `SU(2)` background `U` on links
(intended: the constrained minimiser of the Wilson action given the coarse field, in a gauge
where all links are `ε/s`-close to `1`); coupling `β` (`g = β^{−1/2}`), soft block-constraint
strength `a`.

`condLaw` is PINNED, on the whole chart domain, by its density relative to the reference
Gaussian `refGauss U a = N(0, (H_s^U(a))⁻¹)`: `w(Ã) = r · exp(condLogDensity(Ã) + ½⟨Ã,HÃ⟩)` for
EVERY `Ã` (`density_formula`), and `r` is then fixed by normalisation (`condLaw_eq`).  The
gnomonic chart covers, link by link, the open hemisphere `{chart(v)·U_ℓ : v ∈ ℝ³}`; given the
Gaussian Lebesgue density `∝ exp(−½⟨Ã,HÃ⟩)` ([written]; not used in Lean), `condLaw` is the law
with Lebesgue density `∝ exp(condLogDensity)`: the soft-constraint (`a`), `ξ = 1`
background-gauge-averaged Wilson density at `U`, WITHOUT Faddeev–Popov determinant, conditioned
on every link lying in its chart hemisphere.  It is the Wilson conditional law only in this
sense: Bałaban's exact conditioning on the coarse field and the FP determinant are not encoded.

The estimate itself is the pair:
* `quad_approx` (quadratic approximation of the conditional log-density, small-field region):
  `|log ρ(Ã) − log ρ(0) + ½⟨Ã, H_s^U(a) Ã⟩| ≤ δ`;
* `large_field_cond`, `large_field_ref` (large-field suppression): both laws give the
  complement of `smallField p` mass at most `εL`.  Because the density is pinned everywhere,
  `large_field_cond` is a statement about the Wilson density, not a free choice.
  `large_field_ref` is expected to follow from existing results (diagonal `G_U(p,p) ≤ 2/m` from
  `balaban_stage3_oneForm_propagator`, a one-dimensional Gaussian tail, a union bound over
  `3·d·(sN)^d` coordinates) [written]; it is not discharged here.

Vacuity history (disclosed): (i) with a free FP parameter, or with the density prescribed only
on the box, the bridge had trivial witnesses (`GaussianComparisonBridge.boxWitness` shows the
generic mechanism).  (ii) Without guards it was still trivially satisfiable at DEGENERATE
parameters: if `H` is singular (e.g. `a = 0`, `U ≡ 1`, constant fields in the kernel; or even
`a > 0` with a flat background admitting covariantly constant, zero-block-average fields),
Mathlib's `⁻¹` gives `refCov = 0` and `refGauss = dirac 0` (also for non-PSD covariance), and
`condLaw = dirac 0`, `p = δ = εL = 0` satisfied every field (an external review kernel-checked
this witness for `U ≡ 1`, `a = 0`, every `β`).  The guards `β_pos`, `a_pos`, `H_posDef` close
this: with `H` positive definite `refGauss` is a non-degenerate Gaussian, and `condLaw` is its
reweighting by a strictly positive density.  `H_posDef` holds under `SmallLinks` with
`bgCoerc > 0` (`oneFormOp_posDef_of_smallLinks`).  Inside the guarded regime the structure has
no free function; it is not known to be satisfiable for any parameters.

Convention: the transporters are `adT U = adMat ∘ inv ∘ U`, the adjoint action under `SU2.mul`
(`conj_pure`); with `Ufine = chart(gA)·U` this matches the transport in `condLogDensity`.

What Bałaban's induction is believed to supply ([conjecture]; citations unverified): a
polymer-LOCAL remainder with activities `O(g^κ)` per block and suppression `e^{−p(g)}` per
large-field block.  The global `δ`, `εL` here are then EXTENSIVE (`quad_approx_of_local`):
proportional to the number of FINE links, `≈ d (sN)^d`, i.e. `≈ d s^d` per block; so the bridge
is informative only on `O(1)` blocks AND with `s = O(1)`, e.g. at the coarsest RG scale on a box
of fixed physical size after rescaling; on a lattice of growing volume it is false as a
uniform statement.  The curvature terms of the true Hessian, the chart non-linearity and the
Haar Jacobian all sit inside the remainder bounded by `δ`. -/
structure WilsonBackgroundBridge (U : Link d s N → SU2) (β a p δ εL : ℝ) where
  β_pos : 0 < β
  a_pos : 0 < a
  H_posDef : (oneFormOp (adT U) a).PosDef
  condLaw : Measure (EuclideanSpace ℝ (AdjForm d s N))
  condLaw_prob : IsProbabilityMeasure condLaw
  w : EuclideanSpace ℝ (AdjForm d s N) → ℝ
  w_meas : Measurable w
  w_nonneg : ∀ A, 0 ≤ w A
  density : condLaw = (refGauss U a).withDensity fun A => ENNReal.ofReal (w A)
  r : ℝ
  density_formula : ∀ A : EuclideanSpace ℝ (AdjForm d s N),
    w A = r * Real.exp (condLogDensity U β a A.ofLp + halfQF U a A.ofLp)
  quad_approx : ∀ A ∈ smallField (d := d) (s := s) (N := N) p,
    |condLogDensity U β a A.ofLp - condLogDensity U β a 0 + halfQF U a A.ofLp| ≤ δ
  large_field_cond : (condLaw (smallField p)ᶜ).toReal ≤ εL
  large_field_ref : (refGauss U a (smallField p)ᶜ).toReal ≤ εL

/-- The named bridge is an instance of the generic one (`V = −(log ρ − log ρ(0) + ½⟨Ã,HÃ⟩)`). -/
noncomputable def WilsonBackgroundBridge.toGeneric {U : Link d s N → SU2} {β a p δ εL : ℝ}
    (B : WilsonBackgroundBridge U β a p δ εL) :
    GaussianComparisonBridge B.condLaw (refGauss U a) (smallField p) δ εL where
  w := B.w
  w_meas := B.w_meas
  w_nonneg := B.w_nonneg
  density := B.density
  Ω_meas := smallField_measurable p
  r := B.r * Real.exp (condLogDensity U β a 0)
  V := fun A => -(condLogDensity U β a A.ofLp - condLogDensity U β a 0 +
    halfQF U a A.ofLp)
  small_field := fun A hA => by
    rw [B.density_formula A, mul_assoc, ← Real.exp_add]
    congr 2; ring
  quad_approx := fun A hA => by rw [abs_neg]; exact B.quad_approx A hA
  large_field_μ := B.large_field_cond
  large_field_ν := B.large_field_ref

/-- **The conditional law is pinned**: it is the reference Gaussian reweighted by
`r · exp(condLogDensity + ½⟨Ã,HÃ⟩)` everywhere, with no free function. -/
theorem WilsonBackgroundBridge.condLaw_eq {U : Link d s N → SU2} {β a p δ εL : ℝ}
    (B : WilsonBackgroundBridge U β a p δ εL) :
    B.condLaw = (refGauss U a).withDensity fun A =>
      ENNReal.ofReal (B.r * Real.exp (condLogDensity U β a A.ofLp + halfQF U a A.ofLp)) := by
  rw [B.density]
  congr 1
  funext A
  rw [B.density_formula A]

/-- **Bridge ⇒ conditional expectations are Gaussian up to `K(θ(δ,εL) + 2εL)`.** -/
theorem WilsonBackgroundBridge.expect_le {U : Link d s N → SU2} {β a p δ εL : ℝ}
    (B : WilsonBackgroundBridge U β a p δ εL)
    (hε : εL < 1) (F : EuclideanSpace ℝ (AdjForm d s N) → ℝ) (hF : Measurable F) {K : ℝ}
    (hK : 0 ≤ K) (hFK : ∀ A, |F A| ≤ K) :
    |∫ A, F A ∂B.condLaw - ∫ A, F A ∂refGauss U a| ≤ K * (bridgeTheta δ εL + 2 * εL) := by
  haveI := B.condLaw_prob
  haveI : IsProbabilityMeasure (refGauss U a) := by unfold refGauss; infer_instance
  exact B.toGeneric.expect_le hε F hF hK hFK

/-! ## 9. From the bridge to the H1 form of `BalabanInterface` -/

section H1

open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.BalabanInterface

variable {L : ℕ} [NeZero L] {βw : ℝ}

local notation "ObsL" => BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))
local notation "μL" => sliceHaar (spatialTorus3D L)

/-- **Representation hypothesis (conversions C1 + C3, NOT proved).** Each hard-mode vacuum
two-point function `⟨h, T^{2N} h⟩` of the actual transfer operator equals the expectation,
under the law `μ` (intended: the Wilson conditional law of the fluctuation field), of a
measurable observable `F_h` bounded by `M ‖h‖²`.  Nothing in MathIR supplies this: it needs
observables in Bałaban's effective densities (C1), the identification of the hard modes with
the fluctuation field (C3), the outer average over coarse fields, and a bridge between the
quaternion `SU2` stack used here and the `SU2Mat` stack of the transfer operator.

Disclosed trivial witness (`HardModeRepresentation.trivial`): the CONSTANT observable
`F_h ≡ ⟨h, T^{2N} h⟩` with `M = 1` satisfies every field (Cauchy–Schwarz and the contraction
`transferOpNorm_l2_contraction`); with it, the reference bound `href` of
`hardModeBound_of_bridge` IS H1-res.  So this structure has C3 content only if `F_h` is a fixed
linearisation map from slice observables to functions of the (local block) fluctuation
coordinates, defined independently of the transfer operator, `N` and `E`; that requirement is
NOT formalised here (a constant also factors through any coordinates). -/
structure HardModeRepresentation (E : PrincipalEigenpair (spatialTorus3D L) βw) (Hard : Set ObsL)
    (τ a : ℝ) {X : Type*} [MeasurableSpace X] (μ : Measure X) where
  F : ObsL → X → ℝ
  F_meas : ∀ h, Measurable (F h)
  M : ℝ
  M_nonneg : 0 ≤ M
  F_bound : ∀ h ∈ Hard, ∀ x, |F h x| ≤ M * l2NormSq μL h
  rep : ∀ h ∈ Hard, l2Inner μL h ((transferOpNorm E)^[2 * ⌈τ / a⌉₊] h) = ∫ x, F h x ∂μ

/-- `|⟨h, T^n h⟩| ≤ ‖h‖²` for the actual normalised transfer operator. -/
theorem abs_inner_iterate_le (E : PrincipalEigenpair (spatialTorus3D L) βw) (n : ℕ) (h : ObsL) :
    |l2Inner μL h ((transferOpNorm E)^[n] h)| ≤ l2NormSq μL h := by
  have hc : ∀ (k : ℕ) (g : ObsL), l2Norm μL ((transferOpNorm E)^[k] g) ≤ l2Norm μL g := by
    intro k
    induction k with
    | zero => intro g; exact le_rfl
    | succ k ih =>
      intro g
      rw [Function.iterate_succ_apply']
      exact (transferOpNorm_l2_contraction E _).trans (ih g)
  have h0 : 0 ≤ l2Norm μL h := by unfold l2Norm; exact Real.sqrt_nonneg _
  calc |l2Inner μL h ((transferOpNorm E)^[n] h)|
      ≤ l2Norm μL h * l2Norm μL ((transferOpNorm E)^[n] h) := abs_l2Inner_le _ _ _
    _ ≤ l2Norm μL h * l2Norm μL h := mul_le_mul_of_nonneg_left (hc n h) h0
    _ = l2NormSq μL h := by rw [← l2Norm_sq]; ring

/-- **The trivial witness of `HardModeRepresentation`** (disclosed; see its docstring). -/
noncomputable def HardModeRepresentation.trivial (E : PrincipalEigenpair (spatialTorus3D L) βw)
    (Hard : Set ObsL) (τ a : ℝ) {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] : HardModeRepresentation E Hard τ a μ where
  F := fun h _ => l2Inner μL h ((transferOpNorm E)^[2 * ⌈τ / a⌉₊] h)
  F_meas := fun _ => measurable_const
  M := 1
  M_nonneg := zero_le_one
  F_bound := fun h _ _ => by rw [one_mul]; exact abs_inner_iterate_le E _ h
  rep := fun h _ => by simp

/-- **Bridge + representation + reference bound ⇒ `BalabanHardModeBound`** (reference +
remainder split): `refCorr h = E_ν F_h` (the Gaussian reference), `θ_ref` from the reference
bound `href` (a CALIBRATION input, e.g. Stage 2's free hard-mode bound — not interacting
content), and remainder `δ_H1 = M (θ(δ,ε) + 2ε)` from the bridge. -/
noncomputable def hardModeBound_of_bridge (E : PrincipalEigenpair (spatialTorus3D L) βw)
    (Hard : Set ObsL) (τ a : ℝ) {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {Ω : Set X} {δ ε : ℝ}
    (B : GaussianComparisonBridge μ ν Ω δ ε) (hε : ε < 1)
    (Rp : HardModeRepresentation E Hard τ a μ) (θref : ℝ)
    (href : ∀ h ∈ Hard, ∫ x, Rp.F h x ∂ν ≤ θref * l2NormSq μL h) :
    BalabanHardModeBound E Hard τ a where
  θ_ref := θref
  δ := Rp.M * (bridgeTheta δ ε + 2 * ε)
  refCorr := fun h => ∫ x, Rp.F h x ∂ν
  ref_bound := href
  remainder := fun h hh => by
    rw [Rp.rep h hh]
    have := B.expect_le hε (Rp.F h) (Rp.F_meas h)
      (mul_nonneg Rp.M_nonneg (l2NormSq_nonneg _ _)) (Rp.F_bound h hh)
    calc _ ≤ Rp.M * l2NormSq μL h * (bridgeTheta δ ε + 2 * ε) := this
      _ = Rp.M * (bridgeTheta δ ε + 2 * ε) * l2NormSq μL h := by ring

/-- **H1-res from the bridge** (via `BalabanHardModeBound.toH1`):
`‖T^N h‖² ≤ (θ_ref + M(θ(δ,ε) + 2ε)) ‖h‖²` on `Hard`, `N = ⌈τ/a⌉₊`. -/
theorem h1_of_bridge (E : PrincipalEigenpair (spatialTorus3D L) βw)
    (Hard : Set ObsL) (τ a : ℝ) {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {Ω : Set X} {δ ε : ℝ}
    (B : GaussianComparisonBridge μ ν Ω δ ε) (hε : ε < 1)
    (Rp : HardModeRepresentation E Hard τ a μ) (θref : ℝ)
    (href : ∀ h ∈ Hard, ∫ x, Rp.F h x ∂ν ≤ θref * l2NormSq μL h) :
    ∀ h ∈ Hard, l2NormSq μL ((transferOpNorm E)^[⌈τ / a⌉₊] h) ≤
      (θref + Rp.M * (bridgeTheta δ ε + 2 * ε)) * l2NormSq μL h :=
  (hardModeBound_of_bridge E Hard τ a B hε Rp θref href).toH1

/-- **The named Wilson bridge ⇒ H1-res**, with the reference Gaussian
`N(0, (−Δ_U + aQ*Q)⁻¹)` as `refCorr`. -/
theorem h1_of_wilsonBackgroundBridge {d s N : ℕ} [NeZero s] [NeZero N]
    (E : PrincipalEigenpair (spatialTorus3D L) βw) (Hard : Set ObsL) (τ a₀ : ℝ)
    {U : Link d s N → SU2} {β a p δ εL : ℝ}
    (B : WilsonBackgroundBridge U β a p δ εL) (hε : εL < 1)
    (Rp : @HardModeRepresentation L _ βw E Hard τ a₀ _ _ B.condLaw) (θref : ℝ)
    (href : ∀ h ∈ Hard, ∫ x, Rp.F h x ∂(refGauss U a) ≤ θref * l2NormSq μL h) :
    ∀ h ∈ Hard, l2NormSq μL ((transferOpNorm E)^[⌈τ / a₀⌉₊] h) ≤
      (θref + Rp.M * (bridgeTheta δ εL + 2 * εL)) * l2NormSq μL h := by
  haveI := B.condLaw_prob
  haveI : IsProbabilityMeasure (refGauss U a) := by unfold refGauss; infer_instance
  exact h1_of_bridge E Hard τ a₀ B.toGeneric hε Rp θref href

end H1

/-- `θ(0,0) = 0`. -/
theorem bridgeTheta_zero : bridgeTheta 0 0 = 0 := by simp [bridgeTheta]

/-- **Size of `θ`:** `θ(δ,ε) ≤ (2δ + ε) e^{2δ} / (1 − ε)` for `δ ≥ 0`, `0 ≤ ε < 1`; so the bridge
remainder is `O(δ + ε)`.  (Numerically `δ = ε = 0.01` gives `θ ≈ 0.0305`.) -/
theorem bridgeTheta_le {δ ε : ℝ} (hδ : 0 ≤ δ) (hε0 : 0 ≤ ε) (hε : ε < 1) :
    bridgeTheta δ ε ≤ (2 * δ + ε) * Real.exp (2 * δ) / (1 - ε) := by
  have hpos : 0 < 1 - ε := by linarith
  have h1 := Real.add_one_le_exp (-(2 * δ))
  have hE : Real.exp (-(2 * δ)) * Real.exp (2 * δ) = 1 := by
    rw [← Real.exp_add]; simp
  have hE1 : 1 ≤ Real.exp (2 * δ) := Real.one_le_exp (by linarith)
  have hkey : Real.exp (2 * δ) - 1 ≤ 2 * δ * Real.exp (2 * δ) := by nlinarith
  unfold bridgeTheta
  rw [div_sub_one hpos.ne', div_le_div_iff_of_pos_right hpos]
  nlinarith

/-- **Stage 3 headline on adjoint 1-forms (actual `SU(2)` background).** Under the small-link
hypothesis, the 1-form background operator `H = oneFormOp (Ad ∘ U) a` is `m`-coercive
(`m = bgCoerc d a ε`), invertible, its inverse decays as `(2/m) e^{−η_U |x−y|₁/s}`, uniformly in
`N` and `s`, and `G_U = H⁻¹` is positive semidefinite, so `refGauss U a = N(0, G_U)` is the
Gaussian with that covariance. -/
theorem balaban_stage3_oneForm_propagator {d s N : ℕ} [NeZero s] [NeZero N] [NeZero d]
    (U : Link d s N → SU2) {a ε : ℝ} (ha : 0 < a) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hU : SmallLinks U ε) (hm : 0 < bgCoerc d a ε) :
    (∀ A : AdjForm d s N → ℝ, bgCoerc d a ε * ∑ p, A p ^ 2 ≤
        ∑ p, A p * (oneFormOp (adT U) a).mulVec A p) ∧
      IsUnit (oneFormOp (adT U) a).det ∧
      (∀ p q : AdjForm d s N, |refCov U a p q| ≤
        (2 / bgCoerc d a ε) * Real.exp (-(bgRate d a (bgCoerc d a ε) * (tdist p.1.1 q.1.1 / s)))) ∧
      (refCov U a).PosSemidef := by
  have hcoer := fun f => bgOp_coercive (fun ℓ => SU2.inv (U ℓ)) ha hε0 hε1 (smallLinks_inv hU) f
  have hdec := oneFormOp_decay_gen (adT U) (fun ℓ => adMat_entry_le (SU2.inv (U ℓ))) ha hm
    hcoer
  exact ⟨oneFormOp_coercive_gen _ hcoer, hdec.1, hdec.2, refCov_posSemidef U hcoer hm.le⟩

end MathIR.YM.BalabanStage3BackgroundField

/-! ## Axiom audit -/

#print axioms MathIR.YM.BalabanStage3BackgroundField.adMat_frob
#print axioms MathIR.YM.BalabanStage3BackgroundField.adMat_frob_le
#print axioms MathIR.YM.BalabanStage3BackgroundField.adMat_entry_le
#print axioms MathIR.YM.BalabanStage3BackgroundField.chartQ_zero
#print axioms MathIR.YM.BalabanStage3BackgroundField.covDiff_mulVec
#print axioms MathIR.YM.BalabanStage3BackgroundField.covLap_quadForm
#print axioms MathIR.YM.BalabanStage3BackgroundField.bgOp_quadForm
#print axioms MathIR.YM.BalabanStage3BackgroundField.transport_sq_ge
#print axioms MathIR.YM.BalabanStage3BackgroundField.covDirichlet_ge
#print axioms MathIR.YM.BalabanStage3BackgroundField.bgOp_coercive_gen
#print axioms MathIR.YM.BalabanStage3BackgroundField.bgOp_coercive
#print axioms MathIR.YM.BalabanStage3BackgroundField.gram_hopping
#print axioms MathIR.YM.BalabanStage3BackgroundField.bgOp_hopping
#print axioms MathIR.YM.BalabanStage3BackgroundField.bgRate_cond
#print axioms MathIR.YM.BalabanStage3BackgroundField.bgOp_decay_gen
#print axioms MathIR.YM.BalabanStage3BackgroundField.balaban_stage3_background_propagator
#print axioms MathIR.YM.BalabanStage3BackgroundField.bgCoerc_ge_half
#print axioms MathIR.YM.BalabanStage3BackgroundField.oneFormOp_coercive_gen
#print axioms MathIR.YM.BalabanStage3BackgroundField.oneFormOp_decay_gen
#print axioms MathIR.YM.BalabanStage3BackgroundField.oneFormOp_trivial_quadForm
#print axioms MathIR.YM.BalabanStage3BackgroundField.perturbed_decay
#print axioms MathIR.YM.BalabanStage3BackgroundField.smallField_measurable
#print axioms MathIR.YM.BalabanStage3BackgroundField.refCov_posSemidef
#print axioms MathIR.YM.BalabanStage3BackgroundField.balaban_stage3_oneForm_propagator
#print axioms MathIR.YM.BalabanStage3BackgroundField.integrable_density
#print axioms MathIR.YM.BalabanStage3BackgroundField.setIntegral_density
#print axioms MathIR.YM.BalabanStage3BackgroundField.integral_density
#print axioms MathIR.YM.BalabanStage3BackgroundField.expect_comparison
#print axioms MathIR.YM.BalabanStage3BackgroundField.GaussianComparisonBridge.ratio_le
#print axioms MathIR.YM.BalabanStage3BackgroundField.GaussianComparisonBridge.expect_le
#print axioms MathIR.YM.BalabanStage3BackgroundField.GaussianComparisonBridge.refl
#print axioms MathIR.YM.BalabanStage3BackgroundField.quad_approx_of_local
#print axioms MathIR.YM.BalabanStage3BackgroundField.WilsonBackgroundBridge.toGeneric
#print axioms MathIR.YM.BalabanStage3BackgroundField.WilsonBackgroundBridge.expect_le
#print axioms MathIR.YM.BalabanStage3BackgroundField.hardModeBound_of_bridge
#print axioms MathIR.YM.BalabanStage3BackgroundField.h1_of_bridge
#print axioms MathIR.YM.BalabanStage3BackgroundField.h1_of_wilsonBackgroundBridge
#print axioms MathIR.YM.BalabanStage3BackgroundField.bridgeTheta_le
#print axioms MathIR.YM.BalabanStage3BackgroundField.WilsonBackgroundBridge.condLaw_eq
#print axioms MathIR.YM.BalabanStage3BackgroundField.GaussianComparisonBridge.boxWitness
#print axioms MathIR.YM.BalabanStage3BackgroundField.abs_inner_iterate_le
#print axioms MathIR.YM.BalabanStage3BackgroundField.HardModeRepresentation.trivial
#print axioms MathIR.YM.BalabanStage3BackgroundField.toVec4_mul
#print axioms MathIR.YM.BalabanStage3BackgroundField.conj_pure
#print axioms MathIR.YM.BalabanStage3BackgroundField.adMat_inv
#print axioms MathIR.YM.BalabanStage3BackgroundField.smallLinks_inv
#print axioms MathIR.YM.BalabanStage3BackgroundField.oneFormOp_posDef_of_smallLinks
