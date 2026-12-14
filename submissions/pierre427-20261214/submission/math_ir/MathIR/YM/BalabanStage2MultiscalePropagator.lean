/-
  MathIR/YM/BalabanStage2MultiscalePropagator.lean
  ------------------------------------------------
  Bałaban programme, Stage 2 (bridge round 2, 2026-12-02), part 1 of 3.
  `leanprover/lean4:v4.32.0`, Mathlib.  Builds on `BalabanStage1BlockPropagator` (main 8f6d64f21).

  The FREE multiscale fluctuation operators of Bałaban's renormalisation group on the actual
  periodic torus `(ℤ/(L^k N)ℤ)^d`, with constants uniform in BOTH the number of blocks `N` and the
  scale `k`.  Main results (kernel-checked; axioms `propext, Classical.choice, Quot.sound`):
  A. `sym_combes_thomas`: a second-order Combes–Thomas estimate (weights `cosh(ηρ) − 1`), proved
     from scratch for any real symmetric coercive matrix; first-order odd terms cancel.
  B. `rgOp a = s²(−Δ) + a s^d Q_s*Q_s` (the operator `Δ_k` in block units, `s = L^k`):
     `rgOp_coercive` (constant `min(1,a)`), `rgOp_hopping`, `rgOp_decay`
     (`|rgOp⁻¹(x,y)| ≤ (2/min(1,a)) e^{−η |x−y|₁/s}`, `η = rgRate d a`).
  C. `blockAvg_comp` (`Q_L ∘ Q_M = Q_{LM}`, so `Q_k` is the `k`-fold composite),
     `blockAvg_mul_transpose` (`QQ* = L^{-d}`), `cov_semigroup`, `blockAvg_cov_step`,
     `noiseCoeff_closed`, `noiseCoeff_bounds`, `scaledAvg_mul_transpose`.
  D. Headlines `balaban_stage2_multiscale` (item 1; fixed `a`), `balaban_stage2_multiscale_band`
     (one constant pair for all recursion strengths `a_j ∈ [a(1−λ), a]`, via `rgOp_decay_band`) and `balabanOp_decay_sharp` (item 4: Stage 1's
     operator decays at rate `η(d, b s^{2−d})/s` per lattice unit instead of `~s^{−(d+1)}`).

  Non-vacuity: the trivial bound is `‖rgOp⁻¹‖ ≤ 1/min(1,a)`; the decay bound beats it only for
  block distances `> ln 2/η`: 4.80 blocks (d = 4, a = 1, η ≈ 0.1443), 3.80 (d = 3, a = 1, η ≈ 0.1826).
  For Stage 1's operator with d = 4, L = 2, b = 1: rate ≈ 0.0510 per lattice unit, prefactor 32,
  informative beyond ≈ 13.6 lattice units (Stage 1: ≈ 2,860).

  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").  classification: derived_lemma (Category A infrastructure).

  what_it_does_not_establish:
  - FREE (Gaussian, quadratic) operators only.  Not UV stability of the interacting theory, not
    a bound on any interacting effective action, not a mass gap; nothing about H1, H2 or the
    infrared problem.
  - Scalar field (and, through Stage 1, the Feynman-gauge componentwise case); no background
    field, no Landau/axial gauge, no Bałaban line averaging of 1-forms.
  - The `k`-uniformity is stated for the block-unit operator with FIXED `a`, which corresponds to
    Bałaban's field rescaling; in unrescaled fields the effective `a` shrinks like `L^{(2−d)k}`
    and the constants are not uniform.  The identification with Bałaban's exact normalisation is
    a written argument with an unverified citation (see BALABAN_STAGE2_REPORT.md).
  - The rate `η` is far from optimal (`~0.14` per block, d = 4); no random-walk expansion.
  - Does NOT verify `src/mlx2/` inference runtime code (`scope: "mlx2_runtime"` is separate).
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import MathIR.YM.BalabanStage1BlockPropagator

set_option autoImplicit false

open scoped BigOperators Matrix
open Finset

namespace MathIR.YM.BalabanStage2MultiscalePropagator

open MathIR.YM.BalabanStage1BlockPropagator

/-! ## Part A. A second-order (symmetric) Combes–Thomas estimate -/

section SymCT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A coercive real matrix has non-zero determinant. -/
theorem det_ne_zero_of_coercive (H : Matrix ι ι ℝ) {m : ℝ} (hm : 0 < m)
    (hcoer : ∀ f : ι → ℝ, m * ∑ x, f x ^ 2 ≤ ∑ x, f x * H.mulVec f x) : H.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have h1 := hcoer v
  simp only [hv, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h1
  have hs : 0 ≤ ∑ x, v x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h0 : ∑ x, v x ^ 2 = 0 := by nlinarith
  apply hv0
  funext x
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg (v y))).mp h0 x
    (Finset.mem_univ x)
  simpa using this

/-- `cosh t - 1 ≤ t²` for `|t| ≤ 1`. -/
theorem cosh_sub_one_le_sq {t : ℝ} (ht : |t| ≤ 1) : Real.cosh t - 1 ≤ t ^ 2 := by
  have h1 := Real.cosh_le_exp_half_sq t
  have ht2 : t ^ 2 ≤ 1 := by
    have := sq_le_sq' (abs_le.mp ht).1 (abs_le.mp ht).2
    simpa using this
  have h2 := exp_sub_one_le_two_mul (t := t ^ 2 / 2) (by positivity) (by linarith)
  linarith

/-- **Second-order Combes–Thomas estimate.** Let `H` be a real symmetric matrix with
`m ‖f‖² ≤ ⟨f, H f⟩`, let `ρ` be a pseudo-distance (`ρ x x = 0`, reverse triangle inequality), and
suppose the *second-order* hopping sums obey `∑_y |H x y| (cosh(η ρ(x,y)) − 1) ≤ δ < m`. Then `H`
is invertible and `|H⁻¹(x,y)| ≤ e^{−η ρ(x,y)} / (m − δ)`.

Unlike the first-order version (weights `e^{ηρ} − 1`), the odd part of the conjugation cancels
in the real quadratic form, so the weights are `cosh(ηρ) − 1 = O(η²ρ²)`.  This is what makes the
rate scale-uniform in block units for `L^{2k}(−Δ)` below. -/
theorem sym_combes_thomas (H : Matrix ι ι ℝ) (ρ : ι → ι → ℝ) {m δ η : ℝ} (hη : 0 ≤ η)
    (hsymm : ∀ x y, H x y = H y x)
    (hcoer : ∀ f : ι → ℝ, m * ∑ x, f x ^ 2 ≤ ∑ x, f x * H.mulVec f x)
    (hρself : ∀ x, ρ x x = 0) (hρtri : ∀ x y z, |ρ x z - ρ y z| ≤ ρ x y)
    (hhop : ∀ x, ∑ y, |H x y| * (Real.cosh (η * ρ x y) - 1) ≤ δ) (hδm : δ < m) :
    IsUnit H.det ∧ ∀ x y, |H⁻¹ x y| ≤ Real.exp (-(η * ρ x y)) / (m - δ) := by
  have hmd : 0 < m - δ := by linarith
  have hdet : IsUnit H.det := by
    rcases isEmpty_or_nonempty ι with hE | ⟨⟨x0⟩⟩
    · rw [Matrix.det_isEmpty]; exact isUnit_one
    · have hδ0 : 0 ≤ δ := le_trans (Finset.sum_nonneg fun y _ => mul_nonneg (abs_nonneg _)
        (by linarith [Real.one_le_cosh (η * ρ x0 y)])) (hhop x0)
      exact isUnit_iff_ne_zero.mpr (det_ne_zero_of_coercive H (by linarith) hcoer)
  refine ⟨hdet, fun x0 y0 => ?_⟩
  set u : ι → ℝ := fun x => H⁻¹ x y0 with hu
  have hHu : ∀ x, H.mulVec u x = if x = y0 then 1 else 0 := by
    intro x
    have : H.mulVec u = (H * H⁻¹).mulVec (Pi.single y0 1) := by
      rw [← Matrix.mulVec_mulVec]
      congr 1
      funext z
      simp [hu, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [this, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    simp [Pi.single_apply]
  set ψ : ι → ℝ := fun x => ρ x y0 with hψ
  set v : ι → ℝ := fun x => Real.exp (η * ψ x) * u x with hv
  have hψ0 : ψ y0 = 0 := hρself y0
  set F : ι → ι → ℝ := fun x y => v x * v y * H x y with hF
  have hFsymm : ∀ x y, F x y = F y x := fun x y => by simp only [hF, hsymm x y]; ring
  set Φ : ℝ := ∑ x, Real.exp (2 * η * ψ x) * u x * H.mulVec u x with hΦ
  -- Φ = u y0 = v y0
  have hΦ1 : Φ = v y0 := by
    rw [hΦ, Fintype.sum_eq_single y0]
    · simp [hHu, hv, hψ0]
    · intro x hx; simp [hHu, hx]
  -- Φ = ∑∑ F x y e^{η(ψx-ψy)}
  have hΦ2 : Φ = ∑ x, ∑ y, F x y * Real.exp (η * (ψ x - ψ y)) := by
    rw [hΦ]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have he : Real.exp (η * ψ x) * Real.exp (η * ψ y) * Real.exp (η * (ψ x - ψ y)) =
        Real.exp (2 * η * ψ x) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    simp only [hF, hv]
    rw [← he]; ring
  have hΦ3 : Φ = ∑ x, ∑ y, F x y * Real.exp (-(η * (ψ x - ψ y))) := by
    rw [hΦ2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hFsymm]; congr 2; ring
  have hΦc : Φ = ∑ x, ∑ y, F x y * Real.cosh (η * (ψ x - ψ y)) := by
    have : 2 * Φ = 2 * ∑ x, ∑ y, F x y * Real.cosh (η * (ψ x - ψ y)) := by
      calc 2 * Φ = Φ + Φ := by ring
        _ = ∑ x, ∑ y, (F x y * Real.exp (η * (ψ x - ψ y)) +
              F x y * Real.exp (-(η * (ψ x - ψ y)))) := by
            have e : Φ + Φ = ∑ x, ∑ y, F x y * Real.exp (η * (ψ x - ψ y)) +
                ∑ x, ∑ y, F x y * Real.exp (-(η * (ψ x - ψ y))) := by
              rw [← hΦ2, ← hΦ3]
            rw [e, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_add_distrib]
        _ = 2 * ∑ x, ∑ y, F x y * Real.cosh (η * (ψ x - ψ y)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Real.cosh_eq]; ring
    linarith
  -- split into ⟨v,Hv⟩ + remainder
  set W : ι → ι → ℝ := fun x y => |H x y| * (Real.cosh (η * (ψ x - ψ y)) - 1) with hW
  have hW0 : ∀ x y, 0 ≤ W x y := fun x y =>
    mul_nonneg (abs_nonneg _) (by linarith [Real.one_le_cosh (η * (ψ x - ψ y))])
  have hWsymm : ∀ x y, W x y = W y x := fun x y => by
    simp only [hW, hsymm x y]
    congr 2
    rw [show η * (ψ y - ψ x) = -(η * (ψ x - ψ y)) by ring, Real.cosh_neg]
  have hWrow : ∀ x, ∑ y, W x y ≤ δ := by
    intro x
    refine le_trans (Finset.sum_le_sum fun y _ => ?_) (hhop x)
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hρ0 : 0 ≤ ρ x y := le_trans (abs_nonneg _) (by simpa [hρself] using hρtri x y y)
    have : Real.cosh (η * (ψ x - ψ y)) ≤ Real.cosh (η * ρ x y) := by
      rw [Real.cosh_le_cosh, abs_mul, abs_of_nonneg hη, abs_of_nonneg (mul_nonneg hη hρ0)]
      exact mul_le_mul_of_nonneg_left (hρtri x y y0) hη
    linarith
  set s : ℝ := ∑ x, v x ^ 2 with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hquad : ∑ x, ∑ y, F x y = ∑ x, v x * H.mulVec v x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hF, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hR : -(δ * s) ≤ ∑ x, ∑ y, F x y * (Real.cosh (η * (ψ x - ψ y)) - 1) := by
    have h1 : ∀ x y, -((v x ^ 2 / 2 + v y ^ 2 / 2) * W x y) ≤
        F x y * (Real.cosh (η * (ψ x - ψ y)) - 1) := by
      intro x y
      have hc : 0 ≤ Real.cosh (η * (ψ x - ψ y)) - 1 := by
        linarith [Real.one_le_cosh (η * (ψ x - ψ y))]
      have hab : |v x * v y| ≤ v x ^ 2 / 2 + v y ^ 2 / 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|v x| - |v y|), sq_abs (v x), sq_abs (v y)]
      have : |F x y * (Real.cosh (η * (ψ x - ψ y)) - 1)| ≤ (v x ^ 2 / 2 + v y ^ 2 / 2) * W x y := by
        simp only [hF, hW]
        rw [abs_mul, abs_mul, abs_of_nonneg hc]
        have := mul_le_mul_of_nonneg_right hab (mul_nonneg (abs_nonneg (H x y)) hc)
        linarith [this]
      linarith [neg_abs_le (F x y * (Real.cosh (η * (ψ x - ψ y)) - 1))]
    have h2 : ∑ x, ∑ y, (v x ^ 2 / 2 + v y ^ 2 / 2) * W x y = ∑ x, v x ^ 2 * ∑ y, W x y := by
      have e1 : ∑ x, ∑ y, v y ^ 2 / 2 * W x y = ∑ x, ∑ y, v x ^ 2 / 2 * W x y := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hWsymm]
      simp only [add_mul, Finset.sum_add_distrib, e1, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    have h3 : ∑ x, v x ^ 2 * ∑ y, W x y ≤ δ * s := by
      rw [hs, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [mul_comm δ]
      exact mul_le_mul_of_nonneg_left (hWrow x) (sq_nonneg _)
    have h4 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
      Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => h1 x y
    simp only [Finset.sum_neg_distrib] at h4
    linarith
  have hlow : (m - δ) * s ≤ v y0 := by
    have hsplit : Φ = ∑ x, ∑ y, F x y + ∑ x, ∑ y, F x y * (Real.cosh (η * (ψ x - ψ y)) - 1) := by
      rw [hΦc, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    have := hcoer v
    rw [← hΦ1, hsplit, hquad]
    nlinarith
  have hvy : v y0 ^ 2 ≤ s := by
    rw [hs]
    exact Finset.single_le_sum (f := fun x => v x ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ y0)
  have hkey : (m - δ) ^ 2 * s ≤ 1 := by
    rcases hs0.lt_or_eq with hpos | hzero
    · have h1 : ((m - δ) * s) ^ 2 ≤ v y0 ^ 2 := by
        have : 0 ≤ (m - δ) * s := by positivity
        nlinarith
      have h2 : (m - δ) ^ 2 * s * s ≤ 1 * s := by nlinarith
      exact le_of_mul_le_mul_right h2 hpos
    · rw [← hzero]; simp
  have hvx : |v x0| ≤ 1 / (m - δ) := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    have hx : v x0 ^ 2 ≤ s := by
      rw [hs]
      exact Finset.single_le_sum (f := fun x => v x ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ x0)
    rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
    nlinarith
  have hux : u x0 = Real.exp (-(η * ψ x0)) * v x0 := by
    simp only [hv, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  show |u x0| ≤ _
  rw [hux, abs_mul, Real.abs_exp]
  calc Real.exp (-(η * ψ x0)) * |v x0| ≤ Real.exp (-(η * ψ x0)) * (1 / (m - δ)) :=
        mul_le_mul_of_nonneg_left hvx (Real.exp_pos _).le
    _ = Real.exp (-(η * ρ x0 y0)) / (m - δ) := by rw [hψ]; ring

end SymCT


/-! ## Part B. Bałaban's fluctuation operator at block side `s`, in block units -/

section Multiscale

variable {d s N : ℕ} [NeZero s] [NeZero N]

/-- **Bałaban's fluctuation operator at block side `s`, measured in block units.**
On the fine torus `(ℤ/sNℤ)^d` with lattice spacing `1/s` in block units (so blocks have unit
size), `−Δ` in block units is `s² (−Δ)` and the unit-volume block average is `Q`; multiplying the
quadratic form by the fine cell volume `s^d` gives the matrix
`H_s(a) = s² (−Δ) + a s^d Q*Q`.  At scale `k` take `s = L^k` (`Q_k` is the `L^k`-block average,
see `blockAvg_comp` for the composition law). -/
noncomputable def rgOp (a : ℝ) : Matrix (Site d s N) (Site d s N) ℝ :=
  ((s : ℝ) ^ 2) • negLap + (a * (s : ℝ) ^ d) • QtQ (d := d) (L := s) (N := N)

theorem rgOp_apply (a : ℝ) (x y : Site d s N) :
    rgOp (d := d) (s := s) (N := N) a x y =
      (s : ℝ) ^ 2 * negLap x y + a * (s : ℝ) ^ d * QtQ (d := d) (L := s) (N := N) x y := by
  simp [rgOp]

theorem rgOp_symm (a : ℝ) (x y : Site d s N) :
    rgOp (d := d) (s := s) (N := N) a x y = rgOp a y x := by
  rw [rgOp_apply, rgOp_apply, negLap_symm, QtQ_apply, QtQ_apply]
  have : (blk y = blk x) ↔ (blk x = blk y) := eq_comm
  simp only [this]

/-- `⟨φ, H_s φ⟩ = s² ⟨φ,−Δφ⟩ + a s^d ‖Qφ‖²`. -/
theorem rgOp_quadForm (a : ℝ) (f : Site d s N → ℝ) :
    ∑ x, f x * (rgOp (d := d) (s := s) (N := N) a).mulVec f x =
      (s : ℝ) ^ 2 * dirichlet f +
        a * (s : ℝ) ^ d * ∑ y, ((blockAvg (d := d) (L := s) (N := N)).mulVec f y) ^ 2 := by
  rw [← negLap_quadForm, ← blockAvg_quadForm, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [rgOp, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- **Scale-uniform coercivity (block units).** `min(1,a) ‖φ‖² ≤ ⟨φ, H_s(a) φ⟩` for every block
side `s ≥ 1` and every number of blocks `N ≥ 1`; the constant depends on `a` only. -/
theorem rgOp_coercive {a : ℝ} (ha : 0 < a) (f : Site d s N → ℝ) :
    min 1 a * ∑ x, f x ^ 2 ≤ ∑ x, f x * (rgOp (d := d) (s := s) (N := N) a).mulVec f x := by
  rw [rgOp_quadForm, norm_sq_split]
  set V := ∑ x, (f x - (blockAvg (d := d) (L := s) (N := N)).mulVec f (blk x)) ^ 2
  set S := ∑ y, ((blockAvg (d := d) (L := s) (N := N)).mulVec f y) ^ 2
  have hV : V ≤ (s : ℝ) ^ 2 * dirichlet f := block_poincare f
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have hm1 : min 1 a ≤ 1 := min_le_left _ _
  have hma : min 1 a ≤ a := min_le_right _ _
  have hm0 : 0 ≤ min 1 a := le_min zero_le_one ha.le
  have hsd : 0 ≤ (s : ℝ) ^ d * S := by positivity
  have hsD : 0 ≤ (s : ℝ) ^ 2 * dirichlet f := mul_nonneg (by positivity) (dirichlet_nonneg f)
  calc min 1 a * (V + (s : ℝ) ^ d * S) = min 1 a * V + min 1 a * ((s : ℝ) ^ d * S) := by ring
    _ ≤ 1 * ((s : ℝ) ^ 2 * dirichlet f) + a * ((s : ℝ) ^ d * S) := by
        gcongr
    _ = (s : ℝ) ^ 2 * dirichlet f + a * (s : ℝ) ^ d * S := by ring

theorem cosh_mono {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) : Real.cosh t ≤ Real.cosh u := by
  rw [Real.cosh_le_cosh, abs_of_nonneg ht, abs_of_nonneg (ht.trans htu)]; exact htu

/-- **Second-order hopping bound in block units**, with the block distance `|x−y|₁ / s`:
`∑_y |H_s(x,y)| (cosh(η|x−y|₁/s) − 1) ≤ 2d s² (cosh(η/s) − 1) + a (cosh(η d) − 1)`. -/
theorem rgOp_hopping {a η : ℝ} (ha : 0 < a) (hη : 0 ≤ η) (x : Site d s N) :
    ∑ y, |rgOp (d := d) (s := s) (N := N) a x y| * (Real.cosh (η * (tdist x y / s)) - 1) ≤
      2 * d * (s : ℝ) ^ 2 * (Real.cosh (η / s) - 1) + a * (Real.cosh (η * d) - 1) := by
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  set Q2 : Site d s N → ℝ := fun y => QtQ (d := d) (L := s) (N := N) x y with hQ2
  set S : Site d s N → ℝ := fun y => ∑ i : Fin d,
    ((if y = x + unitVec i then (1 : ℝ) else 0) + (if y = x - unitVec i then 1 else 0)) with hS
  have hc1 : 0 ≤ Real.cosh (η / s) - 1 := by linarith [Real.one_le_cosh (η / s)]
  have hc2 : 0 ≤ Real.cosh (η * d) - 1 := by linarith [Real.one_le_cosh (η * d)]
  set B : Site d s N → ℝ := fun y =>
    (s : ℝ) ^ 2 * S y * (Real.cosh (η / s) - 1) +
      a * (s : ℝ) ^ d * Q2 y * (Real.cosh (η * d) - 1) with hB
  have hSnn : ∀ y, 0 ≤ S y := fun y => Finset.sum_nonneg fun i _ => by positivity
  have hB_nn : ∀ y, 0 ≤ B y := fun y => by
    have := hSnn y
    have : 0 ≤ Q2 y := QtQ_nonneg x y
    simp only [hB]; positivity
  have hpt : ∀ y, |rgOp (d := d) (s := s) (N := N) a x y| *
      (Real.cosh (η * (tdist x y / s)) - 1) ≤ B y := by
    intro y
    by_cases hyx : y = x
    · subst hyx; simp [tdist_self, hB_nn]
    have hw : 0 ≤ Real.cosh (η * (tdist x y / s)) - 1 := by
      linarith [Real.one_le_cosh (η * (tdist x y / s))]
    have habs : |rgOp (d := d) (s := s) (N := N) a x y| ≤ (s : ℝ) ^ 2 * S y + a * (s : ℝ) ^ d * Q2 y := by
      rw [rgOp_apply]
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (s : ℝ) ^ 2),
        negLap_abs_offdiag x y hyx,
        abs_of_nonneg (mul_nonneg (by positivity) (QtQ_nonneg x y))]
    have hSw : S y * (Real.cosh (η * (tdist x y / s)) - 1) ≤ S y * (Real.cosh (η / s) - 1) := by
      simp only [hS, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [add_mul, add_mul]
      have key : tdist x y ≤ 1 → Real.cosh (η * (tdist x y / s)) ≤ Real.cosh (η / s) := by
        intro h1
        apply cosh_mono (by have := tdist_nonneg x y; positivity)
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right (by nlinarith) hs.le
      refine add_le_add ?_ ?_
      · split_ifs with h
        · have := tdist_add_unitVec_le x i; rw [← h] at this
          linarith [key this]
        · simp
      · split_ifs with h
        · have := tdist_sub_unitVec_le x i; rw [← h] at this
          linarith [key this]
        · simp
    have hQw : Q2 y * (Real.cosh (η * (tdist x y / s)) - 1) ≤
        Q2 y * (Real.cosh (η * d) - 1) := by
      by_cases hb : blk y = blk x
      · have h1 := tdist_le_of_blk_eq x y hb
        have : tdist x y / s ≤ d := by rw [div_le_iff₀ hs]; linarith
        have := cosh_mono (by have := tdist_nonneg x y; positivity)
          (mul_le_mul_of_nonneg_left this hη)
        have : 0 ≤ Q2 y := QtQ_nonneg x y
        gcongr
      · have : Q2 y = 0 := by simp only [hQ2, QtQ_apply, if_neg hb]
        simp [this]
    calc |rgOp (d := d) (s := s) (N := N) a x y| * (Real.cosh (η * (tdist x y / s)) - 1)
        ≤ ((s : ℝ) ^ 2 * S y + a * (s : ℝ) ^ d * Q2 y) * (Real.cosh (η * (tdist x y / s)) - 1) :=
          mul_le_mul_of_nonneg_right habs hw
      _ = (s : ℝ) ^ 2 * (S y * (Real.cosh (η * (tdist x y / s)) - 1)) +
            a * (s : ℝ) ^ d * (Q2 y * (Real.cosh (η * (tdist x y / s)) - 1)) := by ring
      _ ≤ (s : ℝ) ^ 2 * (S y * (Real.cosh (η / s) - 1)) +
            a * (s : ℝ) ^ d * (Q2 y * (Real.cosh (η * d) - 1)) := by
          gcongr
      _ = B y := by simp only [hB]; ring
  have hsumS : ∑ y, S y = 2 * d := by
    simp only [hS]
    rw [Finset.sum_comm]
    simp [Finset.sum_add_distrib]
    ring
  have hsumQ : ∑ y, Q2 y = 1 / (s : ℝ) ^ d := by
    simp only [hQ2, QtQ_apply]
    rw [sum_fiber_const]
    field_simp
  calc ∑ y, |rgOp (d := d) (s := s) (N := N) a x y| * (Real.cosh (η * (tdist x y / s)) - 1)
      ≤ ∑ y, B y := Finset.sum_le_sum fun y _ => hpt y
    _ = (s : ℝ) ^ 2 * (∑ y, S y) * (Real.cosh (η / s) - 1) +
          a * (s : ℝ) ^ d * (∑ y, Q2 y) * (Real.cosh (η * d) - 1) := by
          simp only [hB, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    _ = 2 * d * (s : ℝ) ^ 2 * (Real.cosh (η / s) - 1) + a * (Real.cosh (η * d) - 1) := by
          rw [hsumS, hsumQ]; field_simp

/-- The scale-independent constant `K(d,a) = 2d + a d²` of the quadratic hopping bound. -/
noncomputable def hopConst (d : ℕ) (a : ℝ) : ℝ := 2 * d + a * (d : ℝ) ^ 2

/-- **The scale-uniform decay rate in block units**
`η(d,a) = min(1/d, √(min(1,a) / (2 K(d,a))))`; it depends on neither `s` (hence the scale `k`)
nor `N`. -/
noncomputable def rgRate (d : ℕ) (a : ℝ) : ℝ :=
  min (1 / (d : ℝ)) (Real.sqrt (min 1 a / (2 * hopConst d a)))

theorem rgRate_pos [NeZero d] {a : ℝ} (ha : 0 < a) : 0 < rgRate d a := by
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have hK : 0 < hopConst d a := by unfold hopConst; positivity
  have hm : 0 < min 1 a := lt_min one_pos ha
  unfold rgRate
  exact lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))

/-- The hopping sum at the rate `rgRate` is at most `min(1,a)/2`, for every block side `s ≥ 1`. -/
theorem rgRate_cond [NeZero d] {a : ℝ} (ha : 0 < a) :
    2 * d * (s : ℝ) ^ 2 * (Real.cosh (rgRate d a / s) - 1) +
        a * (Real.cosh (rgRate d a * d) - 1) ≤ min 1 a / 2 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast NeZero.one_le
  have hs : (0 : ℝ) < s := by linarith
  have hK : 0 < hopConst d a := by unfold hopConst; positivity
  have hm : 0 < min 1 a := lt_min one_pos ha
  set η := rgRate d a with hη
  have hη0 : 0 < η := rgRate_pos ha
  have hη1 : η ≤ 1 / d := min_le_left _ _
  have hη2 : η ≤ Real.sqrt (min 1 a / (2 * hopConst d a)) := min_le_right _ _
  have hηd : η * d ≤ 1 := by rw [le_div_iff₀ (by linarith)] at hη1; exact hη1
  have hηsq : η ^ 2 ≤ min 1 a / (2 * hopConst d a) := by
    have := pow_le_pow_left₀ hη0.le hη2 2
    rwa [Real.sq_sqrt (by positivity)] at this
  have hηs : η / s ≤ 1 := by
    rw [div_le_iff₀ hs]; nlinarith
  have h1 : Real.cosh (η / s) - 1 ≤ (η / s) ^ 2 :=
    cosh_sub_one_le_sq (by rw [abs_of_nonneg (by positivity)]; exact hηs)
  have h2 : Real.cosh (η * d) - 1 ≤ (η * d) ^ 2 :=
    cosh_sub_one_le_sq (by rw [abs_of_nonneg (by positivity)]; exact hηd)
  calc 2 * d * (s : ℝ) ^ 2 * (Real.cosh (η / s) - 1) + a * (Real.cosh (η * d) - 1)
      ≤ 2 * d * (s : ℝ) ^ 2 * (η / s) ^ 2 + a * (η * d) ^ 2 := by gcongr
    _ = hopConst d a * η ^ 2 := by unfold hopConst; field_simp
    _ ≤ hopConst d a * (min 1 a / (2 * hopConst d a)) := by gcongr
    _ = min 1 a / 2 := by field_simp

/-- **Scale-uniform exponential decay in block units.** For every block side `s ≥ 1` and every
`N ≥ 1`, `H_s(a)` is invertible and
`|H_s(a)⁻¹(x,y)| ≤ (2/min(1,a)) · exp(−η(d,a) · |x−y|₁ / s)`. -/
theorem rgOp_decay [NeZero d] {a : ℝ} (ha : 0 < a) :
    IsUnit (rgOp (d := d) (s := s) (N := N) a).det ∧
      ∀ x y : Site d s N, |(rgOp (d := d) (s := s) (N := N) a)⁻¹ x y| ≤
        (2 / min 1 a) * Real.exp (-(rgRate d a * (tdist x y / s))) := by
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have hm : 0 < min 1 a := lt_min one_pos ha
  have := sym_combes_thomas (rgOp (d := d) (s := s) (N := N) a) (fun x y => tdist x y / s)
    (m := min 1 a) (δ := min 1 a / 2) (rgRate_pos ha).le (rgOp_symm a)
    (rgOp_coercive ha) (fun x => by simp [tdist_self])
    (fun x y z => by
      rw [← sub_div, abs_div, abs_of_pos hs]
      exact div_le_div_of_nonneg_right (abs_tdist_sub_le x y z) hs.le)
    (fun x => le_trans (rgOp_hopping ha (rgRate_pos ha).le x) (rgRate_cond ha))
    (by linarith)
  refine ⟨this.1, fun x y => ?_⟩
  refine le_trans (this.2 x y) (le_of_eq ?_)
  have : min 1 a - min 1 a / 2 = min 1 a / 2 := by ring
  rw [this]; field_simp

/-- Hopping condition for ANY rate `η ∈ [0, 1/d]` with `η² ≤ min(1,a)/(2K(d,a))`. -/
theorem rate_cond_of [NeZero d] {a η : ℝ} (ha : 0 < a) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / d)
    (hηsq : η ^ 2 ≤ min 1 a / (2 * hopConst d a)) :
    2 * d * (s : ℝ) ^ 2 * (Real.cosh (η / s) - 1) + a * (Real.cosh (η * d) - 1) ≤
      min 1 a / 2 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast NeZero.one_le
  have hs : (0 : ℝ) < s := by linarith
  have hK : 0 < hopConst d a := by unfold hopConst; positivity
  have hηd : η * d ≤ 1 := by rw [le_div_iff₀ (by linarith)] at hη1; exact hη1
  have hηs : η / s ≤ 1 := by
    rw [div_le_iff₀ hs]; nlinarith
  have h1 : Real.cosh (η / s) - 1 ≤ (η / s) ^ 2 :=
    cosh_sub_one_le_sq (by rw [abs_of_nonneg (by positivity)]; exact hηs)
  have h2 : Real.cosh (η * d) - 1 ≤ (η * d) ^ 2 :=
    cosh_sub_one_le_sq (by rw [abs_of_nonneg (by positivity)]; exact hηd)
  calc 2 * d * (s : ℝ) ^ 2 * (Real.cosh (η / s) - 1) + a * (Real.cosh (η * d) - 1)
      ≤ 2 * d * (s : ℝ) ^ 2 * (η / s) ^ 2 + a * (η * d) ^ 2 := by gcongr
    _ = hopConst d a * η ^ 2 := by unfold hopConst; field_simp
    _ ≤ hopConst d a * (min 1 a / (2 * hopConst d a)) := by gcongr
    _ = min 1 a / 2 := by field_simp

/-- **Rate valid on a whole band of constraint strengths** `a' ∈ [a₀, a₁]`:
`η_band = min(1/d, √(min(1,a₀)/(2K(d,a₁))))` (a monotone lower envelope of `rgRate`). -/
noncomputable def bandRate (d : ℕ) (a₀ a₁ : ℝ) : ℝ :=
  min (1 / (d : ℝ)) (Real.sqrt (min 1 a₀ / (2 * hopConst d a₁)))

theorem bandRate_pos [NeZero d] {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (h01 : a₀ ≤ a₁) :
    0 < bandRate d a₀ a₁ := by
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have ha1 : 0 < a₁ := by linarith
  have hK : 0 < hopConst d a₁ := by unfold hopConst; positivity
  have hm : 0 < min 1 a₀ := lt_min one_pos ha₀
  unfold bandRate
  exact lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))

/-- **Band-uniform decay and coercivity.** For every `a' ∈ [a₀, a₁]` (`a₀ > 0`), every block
side `s` and every `N`: `min(1,a₀)‖φ‖² ≤ ⟨φ, H_s(a')φ⟩` and
`|H_s(a')⁻¹(x,y)| ≤ (2/min(1,a₀)) e^{−η_band |x−y|₁/s}`, one constant pair for the whole band. -/
theorem rgOp_decay_band [NeZero d] {a₀ a₁ a' : ℝ} (ha₀ : 0 < a₀) (h0 : a₀ ≤ a')
    (h1 : a' ≤ a₁) :
    (∀ f : Site d s N → ℝ, min 1 a₀ * ∑ x, f x ^ 2 ≤
        ∑ x, f x * (rgOp (d := d) (s := s) (N := N) a').mulVec f x) ∧
    IsUnit (rgOp (d := d) (s := s) (N := N) a').det ∧
      ∀ x y : Site d s N, |(rgOp (d := d) (s := s) (N := N) a')⁻¹ x y| ≤
        (2 / min 1 a₀) * Real.exp (-(bandRate d a₀ a₁ * (tdist x y / s))) := by
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have ha' : 0 < a' := by linarith
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have hm0 : 0 < min 1 a₀ := lt_min one_pos ha₀
  have hm' : 0 < min 1 a' := lt_min one_pos ha'
  have hmle : min 1 a₀ ≤ min 1 a' := min_le_min le_rfl h0
  have hK' : 0 < hopConst d a' := by unfold hopConst; positivity
  have hKle : hopConst d a' ≤ hopConst d a₁ := by unfold hopConst; gcongr
  set η := bandRate d a₀ a₁ with hη
  have hη0 : 0 < η := bandRate_pos ha₀ (h0.trans h1)
  have hη1 : η ≤ 1 / d := min_le_left _ _
  have hηsq : η ^ 2 ≤ min 1 a' / (2 * hopConst d a') := by
    have hη2 : η ≤ Real.sqrt (min 1 a₀ / (2 * hopConst d a₁)) := min_le_right _ _
    have := pow_le_pow_left₀ hη0.le hη2 2
    have hK1 : 0 < hopConst d a₁ := lt_of_lt_of_le hK' hKle
    rw [Real.sq_sqrt (div_nonneg hm0.le (by linarith))] at this
    refine this.trans ?_
    exact div_le_div₀ hm'.le hmle (by linarith) (by linarith)
  have hcoer : ∀ f : Site d s N → ℝ, min 1 a₀ * ∑ x, f x ^ 2 ≤
      ∑ x, f x * (rgOp (d := d) (s := s) (N := N) a').mulVec f x := fun f =>
    le_trans (mul_le_mul_of_nonneg_right hmle (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (rgOp_coercive ha' f)
  have := sym_combes_thomas (rgOp (d := d) (s := s) (N := N) a') (fun x y => tdist x y / s)
    (m := min 1 a') (δ := min 1 a' / 2) hη0.le (rgOp_symm a') (rgOp_coercive ha')
    (fun x => by simp [tdist_self])
    (fun x y z => by
      rw [← sub_div, abs_div, abs_of_pos hs]
      exact div_le_div_of_nonneg_right (abs_tdist_sub_le x y z) hs.le)
    (fun x => le_trans (rgOp_hopping ha' hη0.le x) (rate_cond_of ha' hη0.le hη1 hηsq))
    (by linarith)
  refine ⟨hcoer, this.1, fun x y => le_trans (this.2 x y) ?_⟩
  have e : min 1 a' - min 1 a' / 2 = min 1 a' / 2 := by ring
  rw [e]
  have hE := (Real.exp_pos (-(η * (tdist x y / s)))).le
  calc Real.exp (-(η * (tdist x y / s))) / (min 1 a' / 2)
      = 2 / min 1 a' * Real.exp (-(η * (tdist x y / s))) := by field_simp
    _ ≤ 2 / min 1 a₀ * Real.exp (-(η * (tdist x y / s))) := by gcongr

end Multiscale


/-! ## Part C. The composite average `Q_k`: composition law and `Q Q* = L^{-d}` -/

section Composition

/-- Transport `ZMod n ≃ ZMod m` along a proof `n = m`. -/
def zcast {n m : ℕ} (h : n = m) : ZMod n ≃ ZMod m := h ▸ Equiv.refl _

theorem zcast_val {n m : ℕ} (h : n = m) (x : ZMod n) : (zcast h x).val = x.val := by
  subst h; rfl

variable {d L M N : ℕ} [NeZero L] [NeZero M] [NeZero N]

omit [NeZero M] in
theorem blk_apply (x : Site d L N) (i : Fin d) : blk x i = (((x i).val / L : ℕ) : ZMod N) := rfl

/-- Reindexing of the finest torus: `(ℤ/(M·(L N))ℤ)^d ≃ (ℤ/((L M)·N)ℤ)^d` (same modulus). -/
def siteCast (h : M * (L * N) = L * M * N) : Site d M (L * N) ≃ Site d (L * M) N :=
  Equiv.piCongrRight fun _ => zcast h

/-- Iterated blocking: the `L`-block of the `M`-block of a fine site is its `(L M)`-block. -/
theorem blk_blk (h : M * (L * N) = L * M * N) (x : Site d M (L * N)) :
    blk (L := L) (N := N) (blk (L := M) (N := L * N) x) =
      blk (L := L * M) (N := N) (siteCast h x) := by
  funext i
  rw [blk_apply, blk_apply, blk_apply]
  simp only [siteCast, Equiv.piCongrRight_apply]
  have hx := ZMod.val_lt (x i)
  have hlt : (x i).val / M < L * N := by
    rw [Nat.div_lt_iff_lt_mul (NeZero.pos M)]; linarith [Nat.mul_comm M (L * N)]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.div_div_eq_div_mul, Nat.mul_comm M L]
  show _ = (((zcast h (x i)).val / (L * M) : ℕ) : ZMod N)
  rw [zcast_val]

/-- The `(L M)`-block average read on the finest torus `(ℤ/(M·(L N))ℤ)^d`. -/
noncomputable def compAvg (h : M * (L * N) = L * M * N) :
    Matrix (Block d N) (Site d M (L * N)) ℝ :=
  fun y x => blockAvg (d := d) (L := L * M) (N := N) y (siteCast h x)

/-- **Composition law of block averaging.** Averaging over `M`-blocks and then over `L`-blocks of
the resulting lattice is averaging over `(L M)`-blocks:
`Q_L ∘ Q_M = Q_{LM}` (up to the reindexing `siteCast` of the finest torus).  With `M = L^k`
this is `Q_{k+1} = Q ∘ Q_k`, so `Q_k` (the `L^k`-block average used in `rgOp` with `s = L^k`)
is the `k`-fold composite of Bałaban's one-step average. -/
theorem blockAvg_comp (h : M * (L * N) = L * M * N) :
    (blockAvg (d := d) (L := L) (N := N)) * (blockAvg (d := d) (L := M) (N := L * N)) =
      compAvg h := by
  funext y x
  unfold compAvg
  rw [Matrix.mul_apply, Fintype.sum_eq_single (blk x)]
  · simp only [blockAvg, if_true, ← blk_blk h x]
    split_ifs <;> push_cast <;> ring
  · intro z hz
    simp only [blockAvg]
    rw [if_neg (Ne.symm hz)]; ring

omit [NeZero M] in
/-- `Q Q* = L^{-d} · 1` on the coarse lattice. -/
theorem blockAvg_mul_transpose :
    (blockAvg (d := d) (L := L) (N := N)) * (blockAvg (d := d) (L := L) (N := N))ᵀ =
      (1 / (L : ℝ) ^ d) • (1 : Matrix (Block d N) (Block d N) ℝ) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  funext y y'
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, blockAvg, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hyy : y = y'
  · subst hyy
    have : ∀ x : Site d L N, (if blk x = y then 1 / (L : ℝ) ^ d else 0) *
        (if blk x = y then 1 / (L : ℝ) ^ d else 0) =
          if blk x = y then (1 / (L : ℝ) ^ d) ^ 2 else 0 := fun x => by split_ifs <;> ring
    simp only [this, sum_fiber_const, if_true]
    field_simp
  · rw [if_neg hyy, mul_zero]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h1 : blk x = y
    · have : ¬ blk x = y' := fun h2 => hyy (h1.symm.trans h2)
      rw [if_neg this, mul_zero]
    · simp [h1]

/-! ### Covariance semigroup of soft RG steps and the coefficients `a_k` -/

/-- **Covariance semigroup of the free soft RG.** If one step maps a coarse covariance
`S = Q₁ G Q₁* + c·1` to `Q₂ S Q₂* + a⁻¹·1` and `Q₂ Q₂* = λ·1`, the result is again of the same
form with the composite average and the new noise coefficient `λ c + a⁻¹`. -/
theorem cov_semigroup {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq κ]
    [DecidableEq ν] (Q₁ : Matrix κ ι ℝ) (Q₂ : Matrix ν κ ℝ) (G : Matrix ι ι ℝ) (lam c a : ℝ)
    (hQQ : Q₂ * Q₂ᵀ = lam • (1 : Matrix ν ν ℝ)) :
    Q₂ * (Q₁ * G * Q₁ᵀ + c • (1 : Matrix κ κ ℝ)) * Q₂ᵀ + a⁻¹ • (1 : Matrix ν ν ℝ) =
      (Q₂ * Q₁) * G * (Q₂ * Q₁)ᵀ + (lam * c + a⁻¹) • (1 : Matrix ν ν ℝ) := by
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQQ,
    smul_smul, Matrix.transpose_mul, add_smul, mul_comm c lam]
  simp only [Matrix.mul_assoc]
  abel

/-- The torus instance: one more `L`-blocking step after `M`-blocking, with `Q Q* = L^{-d}`. -/
theorem blockAvg_cov_step {d L M N : ℕ} [NeZero L] [NeZero M] [NeZero N]
    (h : M * (L * N) = L * M * N) (G : Matrix (Site d M (L * N)) (Site d M (L * N)) ℝ)
    (c a : ℝ) :
    blockAvg (d := d) (L := L) (N := N) *
        (blockAvg (d := d) (L := M) (N := L * N) * G * (blockAvg (L := M) (N := L * N))ᵀ +
          c • (1 : Matrix (Site d L N) (Site d L N) ℝ)) * (blockAvg (L := L) (N := N))ᵀ +
        a⁻¹ • (1 : Matrix (Block d N) (Block d N) ℝ) =
      compAvg (d := d) h * G * (compAvg (d := d) h)ᵀ +
        (c / (L : ℝ) ^ d + a⁻¹) • (1 : Matrix (Block d N) (Block d N) ℝ) := by
  rw [cov_semigroup _ _ G (1 / (L : ℝ) ^ d) c a blockAvg_mul_transpose, blockAvg_comp h]
  congr 2
  ring

/-- The noise coefficients `c_0 = 0`, `c_{k+1} = λ c_k + a⁻¹` (`a_k = 1/c_k`). -/
noncomputable def noiseCoeff (lam a : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => lam * noiseCoeff lam a k + a⁻¹

/-- Closed form: `c_k (1 − λ) = a⁻¹ (1 − λ^k)`. -/
theorem noiseCoeff_closed (lam a : ℝ) (k : ℕ) :
    noiseCoeff lam a k * (1 - lam) = a⁻¹ * (1 - lam ^ k) := by
  induction k with
  | zero => simp [noiseCoeff]
  | succ k ih =>
    simp only [noiseCoeff, pow_succ]
    linear_combination lam * ih

/-- Scale-uniform bounds: for `0 ≤ λ < 1`, `a > 0`, `k ≥ 1`: `a⁻¹ ≤ c_k ≤ a⁻¹/(1−λ)`, i.e. the
effective constraint strengths satisfy `a(1−λ) ≤ a_k ≤ a`.  With Bałaban's field rescaling
(`λ = L^{-2}`, see `scaledAvg_mul_transpose`) this is `a_k = a(1−L^{-2})/(1−L^{-2k})`. -/
theorem noiseCoeff_bounds {lam a : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam < 1) (ha : 0 < a) (k : ℕ) :
    0 ≤ noiseCoeff lam a k ∧ noiseCoeff lam a k ≤ a⁻¹ / (1 - lam) ∧
      (1 ≤ k → a⁻¹ ≤ noiseCoeff lam a k) := by
  have h1l : 0 < 1 - lam := by linarith
  have hai : 0 < a⁻¹ := inv_pos.mpr ha
  induction k with
  | zero => simp [noiseCoeff]; positivity
  | succ k ih =>
    obtain ⟨h0, hup, _⟩ := ih
    refine ⟨?_, ?_, fun _ => ?_⟩
    · simp only [noiseCoeff]; positivity
    · simp only [noiseCoeff]
      rw [le_div_iff₀ h1l] at hup ⊢
      nlinarith
    · simp only [noiseCoeff]; nlinarith

/-- With Bałaban's rescaled average `Q' = L^{(d−2)/2} Q`, `Q' Q'* = L^{-2}`. -/
theorem scaledAvg_mul_transpose {d L N : ℕ} [NeZero L] [NeZero N] :
    (Real.sqrt ((L : ℝ) ^ d / (L : ℝ) ^ 2) • blockAvg (d := d) (L := L) (N := N)) *
        (Real.sqrt ((L : ℝ) ^ d / (L : ℝ) ^ 2) • blockAvg (d := d) (L := L) (N := N))ᵀ =
      (1 / (L : ℝ) ^ 2) • (1 : Matrix (Block d N) (Block d N) ℝ) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, blockAvg_mul_transpose,
    smul_smul, Real.mul_self_sqrt (by positivity)]
  congr 1
  field_simp

end Composition

/-! ## Part D. Headline: the free multiscale fluctuation operators, uniform in `N` and `k` -/

section Headline

variable {d L : ℕ}

/-- **Stage 2 headline (item 1).** Fix `d ≥ 1`, `L ≥ 1`, `a > 0`.  For **every** scale `k` and
**every** number of blocks `N`, on the fine torus `(ℤ/(L^k N)ℤ)^d` with the composite average
`Q_k` over `L^k`-blocks and the fluctuation operator in block units
`Δ_k = L^{2k}(−Δ) + a L^{dk} Q_k* Q_k` (`rgOp` with `s = L^k`):
1. block Poincaré with constant `L^{2k}` (the matching power for the `L^{-2k}` scaling);
2. coercivity `min(1,a) ‖φ‖² ≤ ⟨φ, Δ_k φ⟩`;
3. `Δ_k` is invertible and `|Δ_k⁻¹(x,y)| ≤ (2/min(1,a)) e^{−η |x−y|₁ / L^k}`
with `min(1,a)` and `η = rgRate d a` independent of `k` and `N`: decay at rate `η` **per block
of scale `k`**.

Normalisation: block units with FIXED `a`, i.e. Bałaban-rescaled fields; the constants are not
uniform in unrescaled fields (there the effective strength is `a L^{(2−d)k} → 0`).  For the
scale-dependent strengths `a_j = 1/c_j ∈ [a(1−λ), a]` of the RG recursion see
`balaban_stage2_multiscale_band`. -/
theorem balaban_stage2_multiscale [NeZero d] [NeZero L] {a : ℝ} (ha : 0 < a) :
    0 < min 1 a ∧ 0 < rgRate d a ∧
    ∀ (k N : ℕ) [NeZero N],
      (∀ f : Site d (L ^ k) N → ℝ,
        ∑ x, (f x - (blockAvg (d := d) (L := L ^ k) (N := N)).mulVec f (blk x)) ^ 2 ≤
          ((L : ℝ) ^ k) ^ 2 * dirichlet f) ∧
      (∀ f : Site d (L ^ k) N → ℝ,
        min 1 a * ∑ x, f x ^ 2 ≤
          ∑ x, f x * (rgOp (d := d) (s := L ^ k) (N := N) a).mulVec f x) ∧
      IsUnit (rgOp (d := d) (s := L ^ k) (N := N) a).det ∧
      ∀ x y : Site d (L ^ k) N, |(rgOp (d := d) (s := L ^ k) (N := N) a)⁻¹ x y| ≤
        (2 / min 1 a) * Real.exp (-(rgRate d a * (tdist x y / (L : ℝ) ^ k))) := by
  refine ⟨lt_min one_pos ha, rgRate_pos ha, fun k N _ => ?_⟩
  have hdec := rgOp_decay (d := d) (s := L ^ k) (N := N) ha
  refine ⟨fun f => ?_, rgOp_coercive ha, hdec.1, fun x y => ?_⟩
  · have := block_poincare (d := d) (L := L ^ k) (N := N) f
    simpa using this
  · have := hdec.2 x y
    simpa using this

/-- `H_s(b s²/s^d) = s² (−Δ + b Q*Q)`: the Stage 1 operator is the block-unit operator rescaled. -/
theorem rgOp_eq_smul_balabanOp {s N : ℕ} [NeZero s] [NeZero N] (b : ℝ) :
    rgOp (d := d) (s := s) (N := N) (b * (s : ℝ) ^ 2 / (s : ℝ) ^ d) =
      ((s : ℝ) ^ 2) • balabanOp (d := d) (L := s) (N := N) b := by
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  funext x y
  rw [rgOp_apply, Matrix.smul_apply, balabanOp_apply, smul_eq_mul]
  field_simp

/-- **Item 4: sharpened Stage 1 decay.** For Stage 1's operator `A = −Δ + b Q*Q` (block side `s`)
and `a' = b s^{2−d}` (written `b s²/s^d`):
`|A⁻¹(x,y)| ≤ s² (2/min(1,a')) exp(−η(d,a') |x−y|₁ / s)`, i.e. a decay rate `η(d,a')/s` per
lattice unit, against Stage 1's `decayRate ~ s^{−(d+1)}`. -/
theorem balabanOp_decay_sharp [NeZero d] {s N : ℕ} [NeZero s] [NeZero N] {b : ℝ} (hb : 0 < b) :
    IsUnit (balabanOp (d := d) (L := s) (N := N) b).det ∧
      ∀ x y : Site d s N, |(balabanOp (d := d) (L := s) (N := N) b)⁻¹ x y| ≤
        (s : ℝ) ^ 2 * (2 / min 1 (b * (s : ℝ) ^ 2 / (s : ℝ) ^ d)) *
          Real.exp (-(rgRate d (b * (s : ℝ) ^ 2 / (s : ℝ) ^ d) * (tdist x y / s))) := by
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  set a' := b * (s : ℝ) ^ 2 / (s : ℝ) ^ d with ha'
  have ha'0 : 0 < a' := by positivity
  have hdec := rgOp_decay (d := d) (s := s) (N := N) ha'0
  set R := rgOp (d := d) (s := s) (N := N) a'
  set B := balabanOp (d := d) (L := s) (N := N) b
  have hRB : R = ((s : ℝ) ^ 2) • B := rgOp_eq_smul_balabanOp b
  have hs2 : (s : ℝ) ^ 2 ≠ 0 := by positivity
  have hBR : B = ((s : ℝ) ^ 2)⁻¹ • R := by
    rw [hRB, smul_smul, inv_mul_cancel₀ hs2, one_smul]
  have hright : B * (((s : ℝ) ^ 2) • R⁻¹) = 1 := by
    rw [hBR, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs2, one_smul,
      Matrix.mul_nonsing_inv _ hdec.1]
  have hBinv : B⁻¹ = ((s : ℝ) ^ 2) • R⁻¹ := Matrix.inv_eq_right_inv hright
  refine ⟨Matrix.isUnit_det_of_right_inverse hright, fun x y => ?_⟩
  rw [hBinv, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hdec.2 x y) (by positivity)

/-- **Band version of the headline (scale-dependent `a_j`).** Let `0 ≤ λ < 1`, `a > 0`, and let
`a_j = 1/c_j` be the constraint strengths of the RG recursion (`c_j = noiseCoeff λ a j`,
`j ≥ 1`), which lie in `[a(1−λ), a]` (`noiseCoeff_bounds`).  Then for every scale `k`, every
`N`, and every `j ≥ 1`, the operator `Δ_k(a_j)` has coercivity `min(1, a(1−λ))` and decay
`(2/min(1,a(1−λ))) e^{−η_band |x−y|₁/L^k}`, `η_band = bandRate d (a(1−λ)) a`: one constant pair
for all `j`, `k`, `N`.  Normalisation as in `balaban_stage2_multiscale` (block units, Bałaban-
rescaled fields; `λ = L^{-2}` for the rescaled average, `scaledAvg_mul_transpose`). -/
theorem balaban_stage2_multiscale_band [NeZero d] [NeZero L] {lam a : ℝ} (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (ha : 0 < a) :
    0 < min 1 (a * (1 - lam)) ∧ 0 < bandRate d (a * (1 - lam)) a ∧
    ∀ (j : ℕ), 1 ≤ j → ∀ (k N : ℕ) [NeZero N],
      (∀ f : Site d (L ^ k) N → ℝ, min 1 (a * (1 - lam)) * ∑ x, f x ^ 2 ≤
        ∑ x, f x * (rgOp (d := d) (s := L ^ k) (N := N) (noiseCoeff lam a j)⁻¹).mulVec f x) ∧
      IsUnit (rgOp (d := d) (s := L ^ k) (N := N) (noiseCoeff lam a j)⁻¹).det ∧
      ∀ x y : Site d (L ^ k) N,
        |(rgOp (d := d) (s := L ^ k) (N := N) (noiseCoeff lam a j)⁻¹)⁻¹ x y| ≤
          (2 / min 1 (a * (1 - lam))) *
            Real.exp (-(bandRate d (a * (1 - lam)) a * (tdist x y / (L : ℝ) ^ k))) := by
  have h1l : 0 < 1 - lam := by linarith
  have ha0 : 0 < a * (1 - lam) := mul_pos ha h1l
  have hle : a * (1 - lam) ≤ a := by nlinarith
  refine ⟨lt_min one_pos ha0, bandRate_pos ha0 hle, fun j hj k N _ => ?_⟩
  obtain ⟨_, hup, hlow⟩ := noiseCoeff_bounds hl0 hl1 ha j
  have hlow := hlow hj
  have hai : 0 < a⁻¹ := inv_pos.mpr ha
  have hc : 0 < noiseCoeff lam a j := lt_of_lt_of_le hai hlow
  have hA0 : a * (1 - lam) ≤ (noiseCoeff lam a j)⁻¹ := by
    rw [le_inv_comm₀ ha0 hc]
    have e : (a * (1 - lam))⁻¹ = a⁻¹ / (1 - lam) := by field_simp
    rw [e]; exact hup
  have hA1 : (noiseCoeff lam a j)⁻¹ ≤ a := by
    rw [inv_le_comm₀ hc ha]; exact hlow
  have := rgOp_decay_band (d := d) (s := L ^ k) (N := N) ha0 hA0 hA1
  refine ⟨this.1, this.2.1, fun x y => ?_⟩
  have h := this.2.2 x y
  simpa using h

end Headline

end MathIR.YM.BalabanStage2MultiscalePropagator

#print axioms MathIR.YM.BalabanStage2MultiscalePropagator.sym_combes_thomas
#print axioms MathIR.YM.BalabanStage2MultiscalePropagator.rgOp_coercive
#print axioms MathIR.YM.BalabanStage2MultiscalePropagator.rgOp_hopping
#print axioms MathIR.YM.BalabanStage2MultiscalePropagator.rgRate_cond
#print axioms MathIR.YM.BalabanStage2MultiscalePropagator.rgOp_decay
#print axioms MathIR.YM.BalabanStage2MultiscalePropagator.blockAvg_comp
#print axioms MathIR.YM.BalabanStage2MultiscalePropagator.blockAvg_mul_transpose
#print axioms MathIR.YM.BalabanStage2MultiscalePropagator.cov_semigroup
#print axioms MathIR.YM.BalabanStage2MultiscalePropagator.blockAvg_cov_step
#print axioms MathIR.YM.BalabanStage2MultiscalePropagator.noiseCoeff_closed
#print axioms MathIR.YM.BalabanStage2MultiscalePropagator.noiseCoeff_bounds
#print axioms MathIR.YM.BalabanStage2MultiscalePropagator.scaledAvg_mul_transpose
#print axioms MathIR.YM.BalabanStage2MultiscalePropagator.balaban_stage2_multiscale
#print axioms MathIR.YM.BalabanStage2MultiscalePropagator.rgOp_eq_smul_balabanOp
#print axioms MathIR.YM.BalabanStage2MultiscalePropagator.balabanOp_decay_sharp
#print axioms MathIR.YM.BalabanStage2MultiscalePropagator.rate_cond_of
#print axioms MathIR.YM.BalabanStage2MultiscalePropagator.rgOp_decay_band
#print axioms MathIR.YM.BalabanStage2MultiscalePropagator.balaban_stage2_multiscale_band
