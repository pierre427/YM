/-
  MathIR/YM/TransferInfiniteTimeLimit.lean
  ----------------------------------------
  Quantitative infinite-time limit for the temporal-gauge SU(2) Wilson transfer operator
  `T = transferOp S β` on a finite spatial slice `S` (`leanprover/lean4:v4.32.0`, Mathlib).

  Setting.  `μ = sliceHaar S`, `E : PrincipalEigenpair S β` (`T ψ₀ = r₀ ψ₀`, `ψ₀ > 0`,
  `‖ψ₀‖₂ = 1`), `T_norm = transferOpNorm E = r₀⁻¹ • T`, and for `0 ≤ β` the Doeblin rate
    `q = gapRate S β = 1 - (kernelCMin S β / kernelCMax S β)²`, `0 ≤ q < 1`,
  which `transferOpNorm_finite_volume_doeblin_gap` provides as a contraction factor of `T_norm`
  on `ψ₀^⊥`.  All vectors are `BoundedMeasurableObs (SpatialConfig S)` with the existing
  `l2Inner` / `l2Norm`; `⟨·,·⟩` below is `l2Inner μ`.

  Results (all for `0 ≤ β` and every `E`).
  * `transferOpNorm_fix_vacuum`, `transferOpNorm_preserves_vacuum_ortho`:
      `T_norm ψ₀ = ψ₀`, and `⟨ψ₀, g⟩ = 0 → ⟨ψ₀, T_norm g⟩ = 0`.
  * `transferOpNorm_pow_sub_vacuum_le`:
      `‖T_norm^n h - ⟨ψ₀,h⟩ ψ₀‖₂ ≤ qⁿ ‖h‖₂`.
  * `matrixElement_sub_vacuum_le`:
      `|⟨u, T_norm^n v⟩ - ⟨u,ψ₀⟩⟨ψ₀,v⟩| ≤ qⁿ ‖u‖₂ ‖v‖₂`.
  * `l2Norm_mul_le`: `(∀ x, |f x| ≤ M) → ‖f * h‖₂ ≤ M ‖h‖₂`.
  * `openChain_twoInsertion_vacuum_limit` (headline): for `∀ x, |f x| ≤ M_f`,
    `∀ x, |g x| ≤ M_g` and all `a b r`,
      `|(r₀^(a+b+r+3))⁻¹ ⟨w, T^(a+1)(f * T^(b+1)(g * T^(r+1) w))⟩
          - ⟨w,ψ₀⟩² ⟨ψ₀ * f, T_norm^(b+1)(g * ψ₀)⟩|
        ≤ M_f M_g ‖w‖₂² (q^(a+1) + q^(r+1))`.
  * `openChain_partition_vacuum_limit`:
      `|(r₀ⁿ)⁻¹ ⟨w, Tⁿ w⟩ - ⟨w,ψ₀⟩²| ≤ qⁿ ‖w‖₂²`
    (and `openChain_partition_vacuum_limit_abr` at `n = a+b+r+3`).
  * `openChain_oneInsertion_vacuum_limit`:
      `|(r₀^(a+r+2))⁻¹ ⟨w, T^(a+1)(f * T^(r+1) w)⟩ - ⟨w,ψ₀⟩² ⟨ψ₀ * f, ψ₀⟩|
        ≤ M_f ‖w‖₂² (q^(a+1) + q^(r+1))`.
  * `l2Inner_vacuum_pos_of_pos`, `bdryObs_vacuum_overlap_pos`: `⟨w, ψ₀⟩ > 0` for strictly
    positive `w`, in particular for the slab boundary vector `bdryObs β = exp((β/2) S₃)`.
  * `openChain_partition_ratio_tendsto`, `openChain_twoInsertion_ratio_tendsto`: the
    corresponding limits as filters, and for `⟨w,ψ₀⟩ ≠ 0` the open-boundary ratio
      `⟨w, T^(n+1)(f * T^(b+1)(g * T^(n+1) w))⟩ / ⟨w, T^(n+b+n+3) w⟩
         → ⟨ψ₀ * f, T_norm^(b+1)(g * ψ₀)⟩`  (`n → ∞`).
  * `bdryObs_twoInsertion_ratio_tendsto`: the same ratio limit for `w = bdryObs β` on
    `spatialTorus3D N` with `E = canonicalPrincipalEigenpair`, without further hypotheses.

  Classification: Category A (finite-dimensional-style spectral bookkeeping: the gap input
  is the existing finite-volume Doeblin bound; nothing here weakens a hypothesis on the
  physical measure or produces a volume-uniform estimate).

  what_it_does_not_establish:
  - The rate degrades with the spatial volume: with the existing constants
    `c_min = exp(-β(|P|+|E|))`, `c_max = exp(β(|P|+|E|))`, one has
    `q = 1 - exp(-4β(|P|+|E|))`, so for `β > 0` the rate `q → 1` as the slice grows.
    No volume-uniform gap and no mass gap follow from this file.
  - Finite spatial slice only; no infinite-volume or continuum statement.
  - The limit vector is the abstract principal eigenfunction `ψ₀` of `E`; no identification
    of `ψ₀` beyond positivity, and no statement about the second eigenvalue other than the
    Doeblin bound.
  - The matrix elements are those of the reduced (temporal-gauge, open-boundary) chain; the
    link to slab integrals is `SlabTransferChainBridge.slab_twoPoint_eq_transfer`, and no
    covariance decay is derived here.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.CanonicalTransferOperatorVacuum
import MathIR.YM.SlabTransferChainBridge
import MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap

set_option maxHeartbeats 400000
set_option autoImplicit false

open MeasureTheory Filter Topology

namespace MathIR.YM.TransferInfiniteTimeLimit

open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum

noncomputable section

variable {S : SpatialSlice} {β : ℝ}

/-! ## The Doeblin rate -/

/-- Finite-volume Doeblin rate `q = 1 - (c_min / c_max)²` of `transferOpNorm` on `ψ₀^⊥`. -/
def gapRate (S : SpatialSlice) (β : ℝ) : ℝ :=
  1 - (kernelCMin S β / kernelCMax S β) ^ 2

lemma gapRate_nonneg (hβ : 0 ≤ β) : 0 ≤ gapRate S β := by
  unfold gapRate
  have h1 : kernelCMin S β / kernelCMax S β ≤ 1 :=
    (div_le_one (kernelCMax_pos S β)).mpr (kernelCMin_le_kernelCMax S hβ)
  have h0 : 0 ≤ kernelCMin S β / kernelCMax S β :=
    (div_pos (kernelCMin_pos S β) (kernelCMax_pos S β)).le
  nlinarith

lemma gapRate_lt_one : gapRate S β < 1 := by
  unfold gapRate
  have := pow_pos (div_pos (kernelCMin_pos S β) (kernelCMax_pos S β)) 2
  linarith

lemma transferOpNorm_gap (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (g : BoundedMeasurableObs (SpatialConfig S)) (hg : l2Inner (sliceHaar S) E.ψ0 g = 0) :
    l2Norm (sliceHaar S) (transferOpNorm E g) ≤ gapRate S β * l2Norm (sliceHaar S) g :=
  (transferOpNorm_finite_volume_doeblin_gap hβ E).2 g hg

/-! ## Vacuum facts -/

lemma l2Inner_psi0_self (E : PrincipalEigenpair S β) :
    l2Inner (sliceHaar S) E.ψ0 E.ψ0 = 1 := by
  rw [l2Inner_self_eq_l2NormSq, E.norm_sq_eq_one]

lemma l2Norm_psi0 (E : PrincipalEigenpair S β) : l2Norm (sliceHaar S) E.ψ0 = 1 := by
  unfold l2Norm
  rw [E.norm_sq_eq_one, Real.sqrt_one]

/-- **(1a)** `T_norm ψ₀ = ψ₀`. -/
theorem transferOpNorm_fix_vacuum (E : PrincipalEigenpair S β) :
    transferOpNorm E E.ψ0 = E.ψ0 :=
  transferOpNorm_eigen E

/-- **(1b)** `T_norm` preserves `ψ₀`-orthogonality. -/
theorem transferOpNorm_preserves_vacuum_ortho (E : PrincipalEigenpair S β)
    {g : BoundedMeasurableObs (SpatialConfig S)} (hg : l2Inner (sliceHaar S) E.ψ0 g = 0) :
    l2Inner (sliceHaar S) E.ψ0 (transferOpNorm E g) = 0 := by
  rw [transferOpNorm_selfAdjoint, transferOpNorm_eigen, hg]

lemma transferOpNorm_pow_succ_apply (E : PrincipalEigenpair S β) (k : ℕ)
    (h : BoundedMeasurableObs (SpatialConfig S)) :
    (transferOpNorm E ^ (k + 1)) h = transferOpNorm E ((transferOpNorm E ^ k) h) := by
  rw [pow_succ']; rfl

lemma transferOpNorm_pow_succ_apply' (E : PrincipalEigenpair S β) (k : ℕ)
    (h : BoundedMeasurableObs (SpatialConfig S)) :
    (transferOpNorm E ^ (k + 1)) h = (transferOpNorm E ^ k) (transferOpNorm E h) := by
  rw [pow_succ]; rfl

lemma transferOpNorm_pow_fix (E : PrincipalEigenpair S β) (n : ℕ) :
    (transferOpNorm E ^ n) E.ψ0 = E.ψ0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [transferOpNorm_pow_succ_apply, ih, transferOpNorm_eigen]

lemma transferOpNorm_pow_selfAdjoint (E : PrincipalEigenpair S β) (n : ℕ)
    (u v : BoundedMeasurableObs (SpatialConfig S)) :
    l2Inner (sliceHaar S) u ((transferOpNorm E ^ n) v) =
      l2Inner (sliceHaar S) ((transferOpNorm E ^ n) u) v := by
  induction n generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [transferOpNorm_pow_succ_apply, transferOpNorm_pow_succ_apply',
      transferOpNorm_selfAdjoint, ih]

lemma transferOpNorm_pow_contraction (E : PrincipalEigenpair S β) (n : ℕ)
    (h : BoundedMeasurableObs (SpatialConfig S)) :
    l2Norm (sliceHaar S) ((transferOpNorm E ^ n) h) ≤ l2Norm (sliceHaar S) h := by
  induction n with
  | zero => exact le_rfl
  | succ k ih =>
    rw [transferOpNorm_pow_succ_apply]
    exact (transferOpNorm_l2_contraction E _).trans ih

lemma transferOpNorm_pow_gap (hβ : 0 ≤ β) (E : PrincipalEigenpair S β) (n : ℕ)
    {g : BoundedMeasurableObs (SpatialConfig S)} (hg : l2Inner (sliceHaar S) E.ψ0 g = 0) :
    l2Norm (sliceHaar S) ((transferOpNorm E ^ n) g) ≤
        gapRate S β ^ n * l2Norm (sliceHaar S) g ∧
      l2Inner (sliceHaar S) E.ψ0 ((transferOpNorm E ^ n) g) = 0 := by
  induction n with
  | zero =>
    refine ⟨?_, hg⟩
    rw [pow_zero, pow_zero, one_mul]
    exact le_rfl
  | succ k ih =>
    rw [transferOpNorm_pow_succ_apply]
    refine ⟨(transferOpNorm_gap hβ E _ ih.2).trans ?_,
      transferOpNorm_preserves_vacuum_ortho E ih.2⟩
    calc gapRate S β * l2Norm (sliceHaar S) ((transferOpNorm E ^ k) g)
        ≤ gapRate S β * (gapRate S β ^ k * l2Norm (sliceHaar S) g) :=
          mul_le_mul_of_nonneg_left ih.1 (gapRate_nonneg hβ)
      _ = gapRate S β ^ (k + 1) * l2Norm (sliceHaar S) g := by ring

lemma vacuum_ortho_part (E : PrincipalEigenpair S β)
    (h : BoundedMeasurableObs (SpatialConfig S)) :
    l2Inner (sliceHaar S) E.ψ0 (h - l2Inner (sliceHaar S) E.ψ0 h • E.ψ0) = 0 := by
  rw [l2Inner_sub_right, l2Inner_smul_right, l2Inner_psi0_self, mul_one, sub_self]

lemma l2Norm_vacuum_ortho_part_le (E : PrincipalEigenpair S β)
    (h : BoundedMeasurableObs (SpatialConfig S)) :
    l2Norm (sliceHaar S) (h - l2Inner (sliceHaar S) E.ψ0 h • E.ψ0) ≤
      l2Norm (sliceHaar S) h := by
  have hp0 : l2Inner (sliceHaar S) (h - l2Inner (sliceHaar S) E.ψ0 h • E.ψ0) E.ψ0 = 0 := by
    rw [l2Inner_comm]; exact vacuum_ortho_part E h
  have hsq : l2NormSq (sliceHaar S) (h - l2Inner (sliceHaar S) E.ψ0 h • E.ψ0) =
      l2NormSq (sliceHaar S) h - (l2Inner (sliceHaar S) E.ψ0 h) ^ 2 := by
    rw [← l2Inner_self_eq_l2NormSq, ← l2Inner_self_eq_l2NormSq]
    conv_lhs => rw [l2Inner_sub_right, l2Inner_smul_right, hp0, mul_zero, sub_zero,
      l2Inner_sub_left, l2Inner_smul_left]
    ring
  unfold l2Norm
  apply Real.sqrt_le_sqrt
  rw [hsq]
  nlinarith [sq_nonneg (l2Inner (sliceHaar S) E.ψ0 h)]

/-! ## Convergence of powers to the vacuum projection -/

/-- **(2)** `‖T_norm^n h - ⟨ψ₀,h⟩ ψ₀‖₂ ≤ qⁿ ‖h‖₂`. -/
theorem transferOpNorm_pow_sub_vacuum_le (hβ : 0 ≤ β) (E : PrincipalEigenpair S β) (n : ℕ)
    (h : BoundedMeasurableObs (SpatialConfig S)) :
    l2Norm (sliceHaar S)
        ((transferOpNorm E ^ n) h - l2Inner (sliceHaar S) E.ψ0 h • E.ψ0) ≤
      gapRate S β ^ n * l2Norm (sliceHaar S) h := by
  have hdec : (transferOpNorm E ^ n) h - l2Inner (sliceHaar S) E.ψ0 h • E.ψ0 =
      (transferOpNorm E ^ n) (h - l2Inner (sliceHaar S) E.ψ0 h • E.ψ0) := by
    rw [map_sub, map_smul, transferOpNorm_pow_fix]
  rw [hdec]
  exact (transferOpNorm_pow_gap hβ E n (vacuum_ortho_part E h)).1.trans
    (mul_le_mul_of_nonneg_left (l2Norm_vacuum_ortho_part_le E h)
      (pow_nonneg (gapRate_nonneg hβ) n))

/-- **(3)** `|⟨u, T_norm^n v⟩ - ⟨u,ψ₀⟩⟨ψ₀,v⟩| ≤ qⁿ ‖u‖₂ ‖v‖₂`. -/
theorem matrixElement_sub_vacuum_le (hβ : 0 ≤ β) (E : PrincipalEigenpair S β) (n : ℕ)
    (u v : BoundedMeasurableObs (SpatialConfig S)) :
    |l2Inner (sliceHaar S) u ((transferOpNorm E ^ n) v) -
        l2Inner (sliceHaar S) u E.ψ0 * l2Inner (sliceHaar S) E.ψ0 v| ≤
      gapRate S β ^ n * l2Norm (sliceHaar S) u * l2Norm (sliceHaar S) v := by
  have heq : l2Inner (sliceHaar S) u ((transferOpNorm E ^ n) v) -
        l2Inner (sliceHaar S) u E.ψ0 * l2Inner (sliceHaar S) E.ψ0 v =
      l2Inner (sliceHaar S) u
        ((transferOpNorm E ^ n) v - l2Inner (sliceHaar S) E.ψ0 v • E.ψ0) := by
    rw [l2Inner_sub_right, l2Inner_smul_right]; ring
  rw [heq]
  calc _ ≤ l2Norm (sliceHaar S) u * l2Norm (sliceHaar S)
          ((transferOpNorm E ^ n) v - l2Inner (sliceHaar S) E.ψ0 v • E.ψ0) :=
        abs_l2Inner_le _ _ _
    _ ≤ l2Norm (sliceHaar S) u * (gapRate S β ^ n * l2Norm (sliceHaar S) v) :=
        mul_le_mul_of_nonneg_left (transferOpNorm_pow_sub_vacuum_le hβ E n v)
          (l2Norm_nonneg _ _)
    _ = _ := by ring

/-! ## Multiplication operators -/

/-- **(4)** Multiplication by a bounded `f` is bounded on `L²`: `‖f * h‖₂ ≤ M ‖h‖₂`. -/
theorem l2Norm_mul_le (f h : BoundedMeasurableObs (SpatialConfig S)) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) :
    l2Norm (sliceHaar S) (f * h) ≤ M * l2Norm (sliceHaar S) h := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1)
  have hsq : l2NormSq (sliceHaar S) (f * h) ≤ M ^ 2 * l2NormSq (sliceHaar S) h := by
    unfold l2NormSq
    rw [← integral_const_mul]
    apply integral_mono (((f * h).pow 2).integrable _) (((h.pow 2).integrable _).const_mul _)
    intro x
    change (f x * h x) ^ 2 ≤ M ^ 2 * (h x) ^ 2
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2
  unfold l2Norm
  calc Real.sqrt (l2NormSq (sliceHaar S) (f * h))
      ≤ Real.sqrt (M ^ 2 * l2NormSq (sliceHaar S) h) := Real.sqrt_le_sqrt hsq
    _ = M * Real.sqrt (l2NormSq (sliceHaar S) h) := by
        rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM0]

/-- Multiplication by `f` as a linear map. -/
def mulOp (f : BoundedMeasurableObs (SpatialConfig S)) :
    BoundedMeasurableObs (SpatialConfig S) →ₗ[ℝ] BoundedMeasurableObs (SpatialConfig S) where
  toFun h := f * h
  map_add' h₁ h₂ := by
    ext x
    simp only [BoundedMeasurableObs.coe_mul, BoundedMeasurableObs.coe_add]
    ring
  map_smul' c h := by
    ext x
    simp only [BoundedMeasurableObs.coe_mul, BoundedMeasurableObs.coe_smul, RingHom.id_apply]
    ring

lemma mul_smul_obs (f z : BoundedMeasurableObs (SpatialConfig S)) (c : ℝ) :
    f * (c • z) = c • (f * z) := by
  ext x
  simp only [BoundedMeasurableObs.coe_mul, BoundedMeasurableObs.coe_smul]
  ring

/-! ## Core estimate -/

lemma vacuum_sandwich_bound (E : PrincipalEigenpair S β)
    (G : BoundedMeasurableObs (SpatialConfig S) →ₗ[ℝ] BoundedMeasurableObs (SpatialConfig S))
    {K : ℝ} (hK : 0 ≤ K)
    (hG : ∀ z, l2Norm (sliceHaar S) (G z) ≤ K * l2Norm (sliceHaar S) z)
    (x y : BoundedMeasurableObs (SpatialConfig S)) (c e₁ e₂ : ℝ)
    (hx : l2Norm (sliceHaar S) (x - c • E.ψ0) ≤ e₁)
    (hy : l2Norm (sliceHaar S) (y - c • E.ψ0) ≤ e₂) :
    |l2Inner (sliceHaar S) x (G y) - c ^ 2 * l2Inner (sliceHaar S) E.ψ0 (G E.ψ0)| ≤
      e₁ * (K * l2Norm (sliceHaar S) y) + |c| * (K * e₂) := by
  have hsplit : l2Inner (sliceHaar S) x (G y) - c ^ 2 * l2Inner (sliceHaar S) E.ψ0 (G E.ψ0) =
      l2Inner (sliceHaar S) (x - c • E.ψ0) (G y) +
        c * l2Inner (sliceHaar S) E.ψ0 (G (y - c • E.ψ0)) := by
    rw [l2Inner_sub_left, l2Inner_smul_left, map_sub, map_smul, l2Inner_sub_right,
      l2Inner_smul_right]
    ring
  rw [hsplit]
  have h1 : |l2Inner (sliceHaar S) (x - c • E.ψ0) (G y)| ≤
      e₁ * (K * l2Norm (sliceHaar S) y) :=
    (abs_l2Inner_le _ _ _).trans
      (mul_le_mul hx (hG y) (l2Norm_nonneg _ _) ((l2Norm_nonneg _ _).trans hx))
  have h2 : |c * l2Inner (sliceHaar S) E.ψ0 (G (y - c • E.ψ0))| ≤ |c| * (K * e₂) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    calc |l2Inner (sliceHaar S) E.ψ0 (G (y - c • E.ψ0))|
        ≤ l2Norm (sliceHaar S) E.ψ0 * l2Norm (sliceHaar S) (G (y - c • E.ψ0)) :=
          abs_l2Inner_le _ _ _
      _ = l2Norm (sliceHaar S) (G (y - c • E.ψ0)) := by rw [l2Norm_psi0, one_mul]
      _ ≤ K * l2Norm (sliceHaar S) (y - c • E.ψ0) := hG _
      _ ≤ K * e₂ := mul_le_mul_of_nonneg_left hy hK
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

lemma abs_l2Inner_vacuum_le (E : PrincipalEigenpair S β)
    (w : BoundedMeasurableObs (SpatialConfig S)) :
    |l2Inner (sliceHaar S) w E.ψ0| ≤ l2Norm (sliceHaar S) w := by
  have := abs_l2Inner_le (sliceHaar S) w E.ψ0
  rwa [l2Norm_psi0, mul_one] at this

lemma transferOpNorm_pow_sub_vacuum_le' (hβ : 0 ≤ β) (E : PrincipalEigenpair S β) (n : ℕ)
    (w : BoundedMeasurableObs (SpatialConfig S)) :
    l2Norm (sliceHaar S)
        ((transferOpNorm E ^ n) w - l2Inner (sliceHaar S) w E.ψ0 • E.ψ0) ≤
      gapRate S β ^ n * l2Norm (sliceHaar S) w := by
  rw [l2Inner_comm]; exact transferOpNorm_pow_sub_vacuum_le hβ E n w

/-- The final arithmetic step shared by the one- and two-insertion bounds. -/
lemma sandwich_arith {qa qr nw ny c K : ℝ} (hqa : 0 ≤ qa) (hqr : 0 ≤ qr) (hnw : 0 ≤ nw)
    (hK : 0 ≤ K) (hny : ny ≤ nw) (hc : |c| ≤ nw) :
    qa * nw * (K * ny) + |c| * (K * (qr * nw)) ≤ K * nw ^ 2 * (qa + qr) := by
  have h1 : qa * nw * (K * ny) ≤ qa * nw * (K * nw) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hny hK) (mul_nonneg hqa hnw)
  have h2 : |c| * (K * (qr * nw)) ≤ nw * (K * (qr * nw)) :=
    mul_le_mul_of_nonneg_right hc (mul_nonneg hK (mul_nonneg hqr hnw))
  nlinarith

/-! ## Normalized open chains -/

/-- Normalized two-insertion open chain converges to the vacuum matrix element. -/
theorem normalized_twoInsertion_sub_vacuum_le (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (w f g : BoundedMeasurableObs (SpatialConfig S)) {Mf Mg : ℝ}
    (hf : ∀ x, |f x| ≤ Mf) (hg : ∀ x, |g x| ≤ Mg) (a b r : ℕ) :
    |l2Inner (sliceHaar S) w ((transferOpNorm E ^ (a + 1))
          (f * (transferOpNorm E ^ (b + 1)) (g * (transferOpNorm E ^ (r + 1)) w))) -
        l2Inner (sliceHaar S) w E.ψ0 ^ 2 *
          l2Inner (sliceHaar S) (E.ψ0 * f) ((transferOpNorm E ^ (b + 1)) (g * E.ψ0))| ≤
      Mf * Mg * l2NormSq (sliceHaar S) w * (gapRate S β ^ (a + 1) + gapRate S β ^ (r + 1)) := by
  set c := l2Inner (sliceHaar S) w E.ψ0 with hc
  have hMf : 0 ≤ Mf := (abs_nonneg _).trans (hf 1)
  have hMg : 0 ≤ Mg := (abs_nonneg _).trans (hg 1)
  set G := mulOp f ∘ₗ (transferOpNorm E ^ (b + 1)) ∘ₗ mulOp g with hGdef
  have hG : ∀ z, l2Norm (sliceHaar S) (G z) ≤ (Mf * Mg) * l2Norm (sliceHaar S) z := by
    intro z
    change l2Norm (sliceHaar S) (f * (transferOpNorm E ^ (b + 1)) (g * z)) ≤ _
    calc _ ≤ Mf * l2Norm (sliceHaar S) ((transferOpNorm E ^ (b + 1)) (g * z)) :=
          l2Norm_mul_le _ _ hf
      _ ≤ Mf * l2Norm (sliceHaar S) (g * z) :=
          mul_le_mul_of_nonneg_left (transferOpNorm_pow_contraction E _ _) hMf
      _ ≤ Mf * (Mg * l2Norm (sliceHaar S) z) :=
          mul_le_mul_of_nonneg_left (l2Norm_mul_le _ _ hg) hMf
      _ = _ := by ring
  have hX : l2Inner (sliceHaar S) w ((transferOpNorm E ^ (a + 1))
          (f * (transferOpNorm E ^ (b + 1)) (g * (transferOpNorm E ^ (r + 1)) w))) =
      l2Inner (sliceHaar S) ((transferOpNorm E ^ (a + 1)) w)
        (G ((transferOpNorm E ^ (r + 1)) w)) := by
    rw [transferOpNorm_pow_selfAdjoint]; rfl
  have hY : l2Inner (sliceHaar S) (E.ψ0 * f) ((transferOpNorm E ^ (b + 1)) (g * E.ψ0)) =
      l2Inner (sliceHaar S) E.ψ0 (G E.ψ0) := by
    unfold l2Inner
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change E.ψ0 x * f x * ((transferOpNorm E ^ (b + 1)) (g * E.ψ0)) x =
      E.ψ0 x * (f x * ((transferOpNorm E ^ (b + 1)) (g * E.ψ0)) x)
    exact mul_assoc _ _ _
  rw [hX, hY]
  refine (vacuum_sandwich_bound E G (mul_nonneg hMf hMg) hG _ _ c _ _
    (transferOpNorm_pow_sub_vacuum_le' hβ E (a + 1) w)
    (transferOpNorm_pow_sub_vacuum_le' hβ E (r + 1) w)).trans ?_
  rw [← l2Norm_sq]
  exact sandwich_arith (pow_nonneg (gapRate_nonneg hβ) _) (pow_nonneg (gapRate_nonneg hβ) _)
    (l2Norm_nonneg _ _) (mul_nonneg hMf hMg) (transferOpNorm_pow_contraction E _ _)
    (abs_l2Inner_vacuum_le E w)

/-- Normalized one-insertion open chain converges to the vacuum expectation. -/
theorem normalized_oneInsertion_sub_vacuum_le (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (w f : BoundedMeasurableObs (SpatialConfig S)) {Mf : ℝ}
    (hf : ∀ x, |f x| ≤ Mf) (a r : ℕ) :
    |l2Inner (sliceHaar S) w ((transferOpNorm E ^ (a + 1))
          (f * (transferOpNorm E ^ (r + 1)) w)) -
        l2Inner (sliceHaar S) w E.ψ0 ^ 2 * l2Inner (sliceHaar S) (E.ψ0 * f) E.ψ0| ≤
      Mf * l2NormSq (sliceHaar S) w * (gapRate S β ^ (a + 1) + gapRate S β ^ (r + 1)) := by
  set c := l2Inner (sliceHaar S) w E.ψ0 with hc
  have hMf : 0 ≤ Mf := (abs_nonneg _).trans (hf 1)
  have hX : l2Inner (sliceHaar S) w ((transferOpNorm E ^ (a + 1))
          (f * (transferOpNorm E ^ (r + 1)) w)) =
      l2Inner (sliceHaar S) ((transferOpNorm E ^ (a + 1)) w)
        (mulOp f ((transferOpNorm E ^ (r + 1)) w)) := by
    rw [transferOpNorm_pow_selfAdjoint]; rfl
  have hY : l2Inner (sliceHaar S) (E.ψ0 * f) E.ψ0 =
      l2Inner (sliceHaar S) E.ψ0 (mulOp f E.ψ0) := by
    unfold l2Inner
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change E.ψ0 x * f x * E.ψ0 x = E.ψ0 x * (f x * E.ψ0 x)
    ring
  rw [hX, hY]
  refine (vacuum_sandwich_bound E (mulOp f) hMf (fun z => l2Norm_mul_le f z hf) _ _ c _ _
    (transferOpNorm_pow_sub_vacuum_le' hβ E (a + 1) w)
    (transferOpNorm_pow_sub_vacuum_le' hβ E (r + 1) w)).trans ?_
  rw [← l2Norm_sq]
  exact sandwich_arith (pow_nonneg (gapRate_nonneg hβ) _) (pow_nonneg (gapRate_nonneg hβ) _)
    (l2Norm_nonneg _ _) hMf (transferOpNorm_pow_contraction E _ _)
    (abs_l2Inner_vacuum_le E w)

/-! ## Unnormalized chains -/

lemma transferOp_eq_smul (E : PrincipalEigenpair S β) :
    transferOp S β = E.r0 • transferOpNorm E := by
  unfold transferOpNorm
  rw [smul_smul, mul_inv_cancel₀ E.r0_pos.ne', one_smul]

lemma transferOp_pow_apply (E : PrincipalEigenpair S β) (k : ℕ)
    (z : BoundedMeasurableObs (SpatialConfig S)) :
    (transferOp S β ^ k) z = E.r0 ^ k • (transferOpNorm E ^ k) z := by
  rw [transferOp_eq_smul E, smul_pow]
  rfl

lemma unnormalize_twoInsertion (E : PrincipalEigenpair S β)
    (w f g : BoundedMeasurableObs (SpatialConfig S)) (a b r : ℕ) :
    (E.r0 ^ (a + b + r + 3))⁻¹ * l2Inner (sliceHaar S) w ((transferOp S β ^ (a + 1))
          (f * (transferOp S β ^ (b + 1)) (g * (transferOp S β ^ (r + 1)) w))) =
      l2Inner (sliceHaar S) w ((transferOpNorm E ^ (a + 1))
          (f * (transferOpNorm E ^ (b + 1)) (g * (transferOpNorm E ^ (r + 1)) w))) := by
  simp only [transferOp_pow_apply E, mul_smul_obs, map_smul, l2Inner_smul_right]
  have hr : E.r0 ≠ 0 := E.r0_pos.ne'
  rw [show a + b + r + 3 = (a + 1) + (b + 1) + (r + 1) by omega, pow_add, pow_add]
  field_simp

lemma unnormalize_oneInsertion (E : PrincipalEigenpair S β)
    (w f : BoundedMeasurableObs (SpatialConfig S)) (a r : ℕ) :
    (E.r0 ^ (a + r + 2))⁻¹ * l2Inner (sliceHaar S) w ((transferOp S β ^ (a + 1))
          (f * (transferOp S β ^ (r + 1)) w)) =
      l2Inner (sliceHaar S) w ((transferOpNorm E ^ (a + 1))
          (f * (transferOpNorm E ^ (r + 1)) w)) := by
  simp only [transferOp_pow_apply E, mul_smul_obs, map_smul, l2Inner_smul_right]
  have hr : E.r0 ≠ 0 := E.r0_pos.ne'
  rw [show a + r + 2 = (a + 1) + (r + 1) by omega, pow_add]
  field_simp

lemma unnormalize_partition (E : PrincipalEigenpair S β)
    (w : BoundedMeasurableObs (SpatialConfig S)) (n : ℕ) :
    (E.r0 ^ n)⁻¹ * l2Inner (sliceHaar S) w ((transferOp S β ^ n) w) =
      l2Inner (sliceHaar S) w ((transferOpNorm E ^ n) w) := by
  rw [transferOp_pow_apply E, l2Inner_smul_right]
  have hr : E.r0 ^ n ≠ 0 := pow_ne_zero n E.r0_pos.ne'
  field_simp

/-- **(5) Headline: open chain → vacuum.**  With `T = transferOp S β`, `T_norm = r₀⁻¹ T`,
    `q = gapRate S β`, sup bounds `M_f`, `M_g`, and any `a b r`:
    `|(r₀^(a+b+r+3))⁻¹ ⟨w, T^(a+1)(f * T^(b+1)(g * T^(r+1) w))⟩
        - ⟨w,ψ₀⟩² ⟨ψ₀ * f, T_norm^(b+1)(g * ψ₀)⟩| ≤ M_f M_g ‖w‖₂² (q^(a+1) + q^(r+1))`. -/
theorem openChain_twoInsertion_vacuum_limit (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (w f g : BoundedMeasurableObs (SpatialConfig S)) {Mf Mg : ℝ}
    (hf : ∀ x, |f x| ≤ Mf) (hg : ∀ x, |g x| ≤ Mg) (a b r : ℕ) :
    |(E.r0 ^ (a + b + r + 3))⁻¹ * l2Inner (sliceHaar S) w ((transferOp S β ^ (a + 1))
          (f * (transferOp S β ^ (b + 1)) (g * (transferOp S β ^ (r + 1)) w))) -
        l2Inner (sliceHaar S) w E.ψ0 ^ 2 *
          l2Inner (sliceHaar S) (E.ψ0 * f) ((transferOpNorm E ^ (b + 1)) (g * E.ψ0))| ≤
      Mf * Mg * l2NormSq (sliceHaar S) w * (gapRate S β ^ (a + 1) + gapRate S β ^ (r + 1)) := by
  rw [unnormalize_twoInsertion]
  exact normalized_twoInsertion_sub_vacuum_le hβ E w f g hf hg a b r

/-- **(5') Partition function:** `|(r₀ⁿ)⁻¹ ⟨w, Tⁿ w⟩ - ⟨w,ψ₀⟩²| ≤ qⁿ ‖w‖₂²`. -/
theorem openChain_partition_vacuum_limit (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (w : BoundedMeasurableObs (SpatialConfig S)) (n : ℕ) :
    |(E.r0 ^ n)⁻¹ * l2Inner (sliceHaar S) w ((transferOp S β ^ n) w) -
        l2Inner (sliceHaar S) w E.ψ0 ^ 2| ≤
      gapRate S β ^ n * l2NormSq (sliceHaar S) w := by
  rw [unnormalize_partition]
  have h := matrixElement_sub_vacuum_le hβ E n w w
  rw [l2Inner_comm (sliceHaar S) E.ψ0 w, mul_assoc, ← sq, ← sq, l2Norm_sq] at h
  exact h

/-- **(5') at `n = a + b + r + 3`:** `Z = ⟨w, T^(a+b+r+3) w⟩`. -/
theorem openChain_partition_vacuum_limit_abr (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (w : BoundedMeasurableObs (SpatialConfig S)) (a b r : ℕ) :
    |(E.r0 ^ (a + b + r + 3))⁻¹ *
          l2Inner (sliceHaar S) w ((transferOp S β ^ (a + b + r + 3)) w) -
        l2Inner (sliceHaar S) w E.ψ0 ^ 2| ≤
      gapRate S β ^ (a + b + r + 3) * l2NormSq (sliceHaar S) w :=
  openChain_partition_vacuum_limit hβ E w (a + b + r + 3)

/-- **(5'') One insertion:**
    `|(r₀^(a+r+2))⁻¹ ⟨w, T^(a+1)(f * T^(r+1) w)⟩ - ⟨w,ψ₀⟩² ⟨ψ₀ * f, ψ₀⟩|
        ≤ M_f ‖w‖₂² (q^(a+1) + q^(r+1))`. -/
theorem openChain_oneInsertion_vacuum_limit (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (w f : BoundedMeasurableObs (SpatialConfig S)) {Mf : ℝ}
    (hf : ∀ x, |f x| ≤ Mf) (a r : ℕ) :
    |(E.r0 ^ (a + r + 2))⁻¹ * l2Inner (sliceHaar S) w ((transferOp S β ^ (a + 1))
          (f * (transferOp S β ^ (r + 1)) w)) -
        l2Inner (sliceHaar S) w E.ψ0 ^ 2 * l2Inner (sliceHaar S) (E.ψ0 * f) E.ψ0| ≤
      Mf * l2NormSq (sliceHaar S) w * (gapRate S β ^ (a + 1) + gapRate S β ^ (r + 1)) := by
  rw [unnormalize_oneInsertion]
  exact normalized_oneInsertion_sub_vacuum_le hβ E w f hf a r

/-! ## Positive vacuum overlap -/

/-- **(6)** `⟨w, ψ₀⟩ > 0` for strictly positive `w`. -/
theorem l2Inner_vacuum_pos_of_pos (E : PrincipalEigenpair S β)
    (w : BoundedMeasurableObs (SpatialConfig S)) (hw : ∀ x, 0 < w x) :
    0 < l2Inner (sliceHaar S) w E.ψ0 := by
  unfold l2Inner
  have hpos : ∀ x, 0 < w x * E.ψ0 x := fun x => mul_pos (hw x) (E.ψ0_pos x)
  rw [integral_pos_iff_support_of_nonneg (fun x => (hpos x).le) ((w * E.ψ0).integrable _)]
  have hsupp : Function.support (fun x => w x * E.ψ0 x) = Set.univ :=
    Set.eq_univ_of_forall fun x => (hpos x).ne'
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- **(6) for the slab boundary vector** `w = bdryObs β = exp((β/2) S₃)`. -/
theorem bdryObs_vacuum_overlap_pos {N : ℕ} [NeZero N]
    (E : PrincipalEigenpair (spatialTorus3D N) β) :
    0 < l2Inner (sliceHaar (spatialTorus3D N)) (SlabTransferChainBridge.bdryObs β) E.ψ0 :=
  l2Inner_vacuum_pos_of_pos E _ (fun _ => Real.exp_pos _)

/-! ## Limits as filters -/

lemma tendsto_gapRate_pow_mul (hβ : 0 ≤ β) (K : ℝ) :
    Tendsto (fun n : ℕ => gapRate S β ^ n * K) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (gapRate_nonneg hβ)
    (gapRate_lt_one (S := S) (β := β))).mul_const K

/-- `(r₀ⁿ)⁻¹ ⟨w, Tⁿ w⟩ → ⟨w,ψ₀⟩²`. -/
theorem openChain_partition_tendsto (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (w : BoundedMeasurableObs (SpatialConfig S)) :
    Tendsto (fun n : ℕ => (E.r0 ^ n)⁻¹ * l2Inner (sliceHaar S) w ((transferOp S β ^ n) w))
      atTop (𝓝 (l2Inner (sliceHaar S) w E.ψ0 ^ 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    (tendsto_gapRate_pow_mul (S := S) hβ (l2NormSq (sliceHaar S) w))
  rw [Real.norm_eq_abs]
  exact openChain_partition_vacuum_limit hβ E w n

/-- Two insertions separated by `b + 1` steps, both `n + 1` steps from the boundaries:
    the normalized chain tends to `⟨w,ψ₀⟩² ⟨ψ₀ * f, T_norm^(b+1)(g * ψ₀)⟩`. -/
theorem openChain_twoInsertion_tendsto (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (w f g : BoundedMeasurableObs (SpatialConfig S)) {Mf Mg : ℝ}
    (hf : ∀ x, |f x| ≤ Mf) (hg : ∀ x, |g x| ≤ Mg) (b : ℕ) :
    Tendsto (fun n : ℕ => (E.r0 ^ (n + b + n + 3))⁻¹ *
        l2Inner (sliceHaar S) w ((transferOp S β ^ (n + 1))
          (f * (transferOp S β ^ (b + 1)) (g * (transferOp S β ^ (n + 1)) w))))
      atTop (𝓝 (l2Inner (sliceHaar S) w E.ψ0 ^ 2 *
        l2Inner (sliceHaar S) (E.ψ0 * f) ((transferOpNorm E ^ (b + 1)) (g * E.ψ0)))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim := ((tendsto_gapRate_pow_mul (S := S) hβ
    (2 * (Mf * Mg * l2NormSq (sliceHaar S) w))).comp (tendsto_add_atTop_nat 1))
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
  rw [Real.norm_eq_abs]
  refine (openChain_twoInsertion_vacuum_limit hβ E w f g hf hg n b n).trans (le_of_eq ?_)
  simp only [Function.comp]
  ring

/-- **Open-boundary ratio limit.**  If `⟨w,ψ₀⟩ ≠ 0`,
    `⟨w, T^(n+1)(f * T^(b+1)(g * T^(n+1) w))⟩ / ⟨w, T^(n+b+n+3) w⟩
       → ⟨ψ₀ * f, T_norm^(b+1)(g * ψ₀)⟩`. -/
theorem openChain_twoInsertion_ratio_tendsto (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (w f g : BoundedMeasurableObs (SpatialConfig S)) {Mf Mg : ℝ}
    (hf : ∀ x, |f x| ≤ Mf) (hg : ∀ x, |g x| ≤ Mg) (b : ℕ)
    (hw : l2Inner (sliceHaar S) w E.ψ0 ≠ 0) :
    Tendsto (fun n : ℕ =>
        l2Inner (sliceHaar S) w ((transferOp S β ^ (n + 1))
          (f * (transferOp S β ^ (b + 1)) (g * (transferOp S β ^ (n + 1)) w))) /
        l2Inner (sliceHaar S) w ((transferOp S β ^ (n + b + n + 3)) w))
      atTop (𝓝 (l2Inner (sliceHaar S) (E.ψ0 * f)
        ((transferOpNorm E ^ (b + 1)) (g * E.ψ0)))) := by
  have hidx : Tendsto (fun n : ℕ => n + b + n + 3) atTop atTop :=
    tendsto_atTop_atTop.2 fun M => ⟨M, fun n hn => by omega⟩
  have hZ := (openChain_partition_tendsto hβ E w).comp hidx
  have hX := openChain_twoInsertion_tendsto hβ E w f g hf hg b
  have hc2 : l2Inner (sliceHaar S) w E.ψ0 ^ 2 ≠ 0 := pow_ne_zero 2 hw
  have hdiv := hX.div hZ hc2
  rw [mul_div_cancel_left₀ _ hc2] at hdiv
  refine hdiv.congr (fun n => ?_)
  have hr : (E.r0 ^ (n + b + n + 3))⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero _ E.r0_pos.ne')
  simp only [Pi.div_apply, Function.comp_apply]
  rw [mul_div_mul_left _ _ hr]

/-- **Instantiation for the slab boundary vector and the canonical vacuum.**  On
    `spatialTorus3D N`, with `w = bdryObs β` and `E = canonicalPrincipalEigenpair`, for every
    `0 ≤ β` and bounded measurable `f`, `g` (sup bounds `M_f`, `M_g`):
    `⟨w, T^(n+1)(f * T^(b+1)(g * T^(n+1) w))⟩ / ⟨w, T^(n+b+n+3) w⟩
       → ⟨ψ₀ * f, T_norm^(b+1)(g * ψ₀)⟩`. -/
theorem bdryObs_twoInsertion_ratio_tendsto {N : ℕ} [NeZero N] (hβ : 0 ≤ β)
    (f g : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N))) {Mf Mg : ℝ}
    (hf : ∀ x, |f x| ≤ Mf) (hg : ∀ x, |g x| ≤ Mg) (b : ℕ) :
    Tendsto (fun n : ℕ =>
        l2Inner (sliceHaar (spatialTorus3D N)) (SlabTransferChainBridge.bdryObs β)
          ((transferOp (spatialTorus3D N) β ^ (n + 1))
            (f * (transferOp (spatialTorus3D N) β ^ (b + 1))
              (g * (transferOp (spatialTorus3D N) β ^ (n + 1))
                (SlabTransferChainBridge.bdryObs β)))) /
        l2Inner (sliceHaar (spatialTorus3D N)) (SlabTransferChainBridge.bdryObs β)
          ((transferOp (spatialTorus3D N) β ^ (n + b + n + 3))
            (SlabTransferChainBridge.bdryObs β)))
      atTop (𝓝 (l2Inner (sliceHaar (spatialTorus3D N))
        ((SU2UnconditionalPerronFrobeniusAndOSGap.canonicalPrincipalEigenpair
          (spatialTorus3D N) β).ψ0 * f)
        ((transferOpNorm (SU2UnconditionalPerronFrobeniusAndOSGap.canonicalPrincipalEigenpair
          (spatialTorus3D N) β) ^ (b + 1))
          (g * (SU2UnconditionalPerronFrobeniusAndOSGap.canonicalPrincipalEigenpair
            (spatialTorus3D N) β).ψ0)))) :=
  openChain_twoInsertion_ratio_tendsto hβ _ _ f g hf hg b
    (bdryObs_vacuum_overlap_pos _).ne'

end

end MathIR.YM.TransferInfiniteTimeLimit

#print axioms MathIR.YM.TransferInfiniteTimeLimit.transferOpNorm_preserves_vacuum_ortho
#print axioms MathIR.YM.TransferInfiniteTimeLimit.transferOpNorm_pow_sub_vacuum_le
#print axioms MathIR.YM.TransferInfiniteTimeLimit.matrixElement_sub_vacuum_le
#print axioms MathIR.YM.TransferInfiniteTimeLimit.l2Norm_mul_le
#print axioms MathIR.YM.TransferInfiniteTimeLimit.openChain_twoInsertion_vacuum_limit
#print axioms MathIR.YM.TransferInfiniteTimeLimit.openChain_partition_vacuum_limit
#print axioms MathIR.YM.TransferInfiniteTimeLimit.openChain_partition_vacuum_limit_abr
#print axioms MathIR.YM.TransferInfiniteTimeLimit.openChain_oneInsertion_vacuum_limit
#print axioms MathIR.YM.TransferInfiniteTimeLimit.l2Inner_vacuum_pos_of_pos
#print axioms MathIR.YM.TransferInfiniteTimeLimit.bdryObs_vacuum_overlap_pos
#print axioms MathIR.YM.TransferInfiniteTimeLimit.openChain_partition_tendsto
#print axioms MathIR.YM.TransferInfiniteTimeLimit.openChain_twoInsertion_tendsto
#print axioms MathIR.YM.TransferInfiniteTimeLimit.openChain_twoInsertion_ratio_tendsto
#print axioms MathIR.YM.TransferInfiniteTimeLimit.bdryObs_twoInsertion_ratio_tendsto
