/-
  MathIR/YM/StrongCouplingTransferGap.lean
  ----------------------------------------
  Volume-uniform transfer-operator contraction for the temporal-gauge 4D SU(2) Wilson
  theory at strong coupling, on vectors `ψ₀ f − ⟨ψ₀ f, ψ₀⟩ ψ₀` built from continuous
  gauge-invariant slice observables `f` (`leanprover/lean4:v4.32.0`, Mathlib).

  Setting.  Spatial slice `S = spatialTorus3D N` (`N ≥ 3`), coupling `0 < β < 1/7`, transfer
  operator `T = transferOp S β`, its Perron–Frobenius eigenpair
  `E = canonicalPrincipalEigenpair S β` (eigenvalue `r₀`, vacuum `ψ₀ > 0`), and the
  vacuum-normalized operator `T_norm = r₀⁻¹ T`.

  Main theorem (`strongCoupling_transfer_gap`).  For every continuous, spatially
  gauge-invariant slice observable `f`, the vacuum-orthogonal vector
    `φ = ψ₀ f − ⟨ψ₀ f, ψ₀⟩ ψ₀`
  satisfies
    `‖T_norm φ‖₂ ≤ 7β ‖φ‖₂`.
  The rate `7β` does not depend on the spatial size `N`.  The statement is not vacuous:
  `plaqObs_vacuumOrtho_ne_zero` shows that for the plaquette trace `f₀ = ½ Re Tr U_{p₀}`
  (continuous and gauge invariant) the vector `φ` is nonzero in `L²`.

  Proof (all steps kernel-checked here or in the cited modules).
  1. `SlabTransferDecay.transfer_matrix_element_pow_decay`: the volume-uniform slab decay
     (7|β| < 1) gives `|Z·M_fg − M_f·M_g| ≤ Z²·C(f,g)·(7β)^{b+1}` for open-boundary transfer
     matrix elements with boundary vector `w = exp((β/2) S₃)`, for all boundary depths.
  2. `TransferInfiniteTimeLimit`: after dividing by `r₀^T`, each matrix element converges
     (geometric Doeblin rate) to `⟨w, ψ₀⟩²` times its vacuum value as both boundary depths
     tend to infinity; `⟨w, ψ₀⟩ > 0`.
  3. Hence `|⟨ψ₀ f, T_norm^m (g ψ₀)⟩ − ⟨ψ₀ f, ψ₀⟩⟨ψ₀ g, ψ₀⟩| ≤ C(f,g)·(7β)^m` for `m ≥ 1`
     (`vacuum_matrix_element_decay`), i.e. `|⟨φ, T_norm^m φ⟩| ≤ C·(7β)^m`.
  4. `TransferGapFromDecay.l2Norm_apply_le_of_even_moment_decay` removes the prefactor.

  Classification: Category A.  A volume-uniform strong-coupling lattice mass gap for SU(2)
  is classical (Osterwalder–Seiler); this is a kernel-checked instance on the actual Wilson
  transfer operator, assembled from the repository's slab decay and Perron–Frobenius vacuum.

  what_it_does_not_establish:
  - Strong coupling only (`β < 1/7`); nothing at intermediate or weak coupling, nothing about
    a continuum limit or the physical mass gap of the continuum theory.
  - The bound is proved on vectors `ψ₀ f − ⟨ψ₀ f, ψ₀⟩ ψ₀` with `f` continuous and gauge
    invariant.  The extension to every bounded measurable gauge-invariant vacuum-orthogonal
    observable is `StrongCouplingTransferGapClosure.strongCoupling_transfer_gap_physical`.
  - Finite spatial torus for each `N`; uniformity in `N` is of the rate, and no
    infinite-volume transfer operator is constructed.
-/
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MathIR.YM.SlabTransferDecay
import MathIR.YM.TransferInfiniteTimeLimit
import MathIR.YM.TransferGapFromDecay

set_option maxHeartbeats 400000
set_option autoImplicit false

open MeasureTheory Filter Topology

namespace MathIR.YM.StrongCouplingTransferGap

open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap
open MathIR.YM.SlabTransferChainBridge
open MathIR.YM.SlabTransferDecay
open MathIR.YM.TransferInfiniteTimeLimit
open MathIR.YM.TransferGapFromDecay

noncomputable section

variable {N : ℕ} [NeZero N]

/-- Unnormalized open-chain matrix elements at boundary depth `n` on both sides. -/
def Zc (β : ℝ) (b n : ℕ) : ℝ :=
  l2Inner (sliceHaar (spatialTorus3D N)) (bdryObs β)
    (((transferOp (spatialTorus3D N) β) ^ (n + b + n + 3)) (bdryObs β))

def Mfg (β : ℝ) (f g : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N))) (b n : ℕ) : ℝ :=
  l2Inner (sliceHaar (spatialTorus3D N)) (bdryObs β)
    (((transferOp (spatialTorus3D N) β) ^ (n + 1))
      (f * ((transferOp (spatialTorus3D N) β) ^ (b + 1))
        (g * ((transferOp (spatialTorus3D N) β) ^ (n + 1)) (bdryObs β))))

def Mf1 (β : ℝ) (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N))) (b n : ℕ) : ℝ :=
  l2Inner (sliceHaar (spatialTorus3D N)) (bdryObs β)
    (((transferOp (spatialTorus3D N) β) ^ (n + 1))
      (f * ((transferOp (spatialTorus3D N) β) ^ (b + n + 2)) (bdryObs β)))

def Mg1 (β : ℝ) (g : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N))) (b n : ℕ) : ℝ :=
  l2Inner (sliceHaar (spatialTorus3D N)) (bdryObs β)
    (((transferOp (spatialTorus3D N) β) ^ (n + b + 2))
      (g * ((transferOp (spatialTorus3D N) β) ^ (n + 1)) (bdryObs β)))

lemma tendsto_shift_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    Tendsto (fun n : ℕ => q ^ (n + k)) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp (tendsto_add_atTop_nat k)

lemma tendsto_of_abs_sub_le {u : ℕ → ℝ} {L : ℝ} {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ n, |u n - L| ≤ e n) : Tendsto u atTop (𝓝 L) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => by rw [Real.norm_eq_abs]; exact h n) he

/-- **Decay of vacuum matrix elements.**  The rate `7β` is uniform in the spatial size; the
    prefactor `transferDecayConst f g` may grow with `N`. -/
theorem vacuum_matrix_element_decay (hN : 3 ≤ N) {β : ℝ} (hβ : 0 < β) (h7 : 7 * β < 1)
    (f g : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N)))
    (hf : Continuous f) (hg : Continuous g)
    (hfi : IsGaugeInvariantObs (spatialTorus3D N) f)
    (hgi : IsGaugeInvariantObs (spatialTorus3D N) g) (b : ℕ) :
    |l2Inner (sliceHaar (spatialTorus3D N)) ((canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0 * f)
        ((transferOpNorm (canonicalPrincipalEigenpair (spatialTorus3D N) β) ^ (b + 1))
          (g * (canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0)) -
      l2Inner (sliceHaar (spatialTorus3D N))
          ((canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0 * f)
          (canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0 *
        l2Inner (sliceHaar (spatialTorus3D N))
          ((canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0 * g)
          (canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0| ≤
      transferDecayConst (f : SpatialConfig (spatialTorus3D N) → ℝ) g * (7 * β) ^ (b + 1) := by
  set E := canonicalPrincipalEigenpair (spatialTorus3D N) β
  set μ := sliceHaar (spatialTorus3D N)
  set w := bdryObs (N := N) β
  set C := transferDecayConst (f : SpatialConfig (spatialTorus3D N) → ℝ) g
  set ρm := (7 * β) ^ (b + 1)
  set κ := l2Inner μ w E.ψ0 ^ 2
  set X := l2Inner μ (E.ψ0 * f) ((transferOpNorm E ^ (b + 1)) (g * E.ψ0))
  set cf := l2Inner μ (E.ψ0 * f) E.ψ0
  set cg := l2Inner μ (E.ψ0 * g) E.ψ0
  obtain ⟨Mf, hMf⟩ := f.bounded'
  obtain ⟨Mg, hMg⟩ := g.bounded'
  have hκ : 0 < κ := pow_pos (bdryObs_vacuum_overlap_pos E) 2
  have hβ0 : 0 ≤ β := hβ.le
  set q := gapRate (spatialTorus3D N) β
  have hq0 : 0 ≤ q := gapRate_nonneg hβ0
  have hq1 : q < 1 := gapRate_lt_one
  set s : ℕ → ℝ := fun n => (E.r0 ^ (n + b + n + 3))⁻¹
  have hs : ∀ n, 0 < s n := fun n => inv_pos.mpr (pow_pos E.r0_pos _)
  -- normalized finite-depth inequality
  have hineq : ∀ n, |s n * Zc (N := N) β b n * (s n * Mfg β f g b n) - s n * Mf1 β f b n *
      (s n * Mg1 β g b n)| ≤ (s n * Zc (N := N) β b n) ^ 2 * C * ρm := by
    intro n
    have hA := transfer_matrix_element_pow_decay hN β (abs_pos.mpr hβ.ne')
      (by rw [abs_of_pos hβ]; exact h7) f g hf hg hfi hgi n b n
    rw [abs_of_pos hβ] at hA
    change |Zc (N := N) β b n * Mfg β f g b n - Mf1 β f b n * Mg1 β g b n| ≤
      (Zc (N := N) β b n) ^ 2 * C * ρm at hA
    have e : s n * Zc (N := N) β b n * (s n * Mfg β f g b n) - s n * Mf1 β f b n * (s n * Mg1 β g b n) =
        s n ^ 2 * (Zc (N := N) β b n * Mfg β f g b n - Mf1 β f b n * Mg1 β g b n) := by ring
    rw [e, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc s n ^ 2 * |Zc (N := N) β b n * Mfg β f g b n - Mf1 β f b n * Mg1 β g b n|
        ≤ s n ^ 2 * ((Zc (N := N) β b n) ^ 2 * C * ρm) := mul_le_mul_of_nonneg_left hA (sq_nonneg _)
      _ = (s n * Zc (N := N) β b n) ^ 2 * C * ρm := by ring
  -- limits
  have hz : Tendsto (fun n => s n * Zc (N := N) β b n) atTop (𝓝 κ) := by
    have h1 := openChain_partition_tendsto hβ0 E w
    exact h1.comp (tendsto_atTop_mono (f := fun n : ℕ => n) (g := fun n => n + b + n + 3)
      (fun n => by omega) tendsto_id)
  have hm : Tendsto (fun n => s n * Mfg β f g b n) atTop (𝓝 (κ * X)) :=
    openChain_twoInsertion_tendsto hβ0 E w f g hMf hMg b
  have hpow : Tendsto (fun n : ℕ => q ^ (b + n + 2)) atTop (𝓝 0) :=
    (tendsto_shift_pow hq0 hq1 (b + 2)).congr (fun n => by rw [show n + (b + 2) = b + n + 2 by omega])
  have hpow' : Tendsto (fun n : ℕ => q ^ (n + b + 2)) atTop (𝓝 0) :=
    (tendsto_shift_pow hq0 hq1 (b + 2)).congr (fun n => by rw [show n + (b + 2) = n + b + 2 by omega])
  have hmf : Tendsto (fun n => s n * Mf1 β f b n) atTop (𝓝 (κ * cf)) := by
    refine tendsto_of_abs_sub_le (e := fun n => Mf * l2NormSq μ w * (q ^ (n + 1) + q ^ (b + n + 2)))
      ?_ (fun n => ?_)
    · simpa using ((tendsto_shift_pow hq0 hq1 1).add hpow).const_mul (Mf * l2NormSq μ w)
    · have h := openChain_oneInsertion_vacuum_limit hβ0 E w f hMf n (b + n + 1)
      rw [show n + (b + n + 1) + 2 = n + b + n + 3 by omega,
        show b + n + 1 + 1 = b + n + 2 by omega] at h
      exact h
  have hmg : Tendsto (fun n => s n * Mg1 β g b n) atTop (𝓝 (κ * cg)) := by
    refine tendsto_of_abs_sub_le (e := fun n => Mg * l2NormSq μ w * (q ^ (n + b + 2) + q ^ (n + 1)))
      ?_ (fun n => ?_)
    · simpa using (hpow'.add (tendsto_shift_pow hq0 hq1 1)).const_mul (Mg * l2NormSq μ w)
    · have h := openChain_oneInsertion_vacuum_limit hβ0 E w g hMg (n + b + 1) n
      rw [show n + b + 1 + n + 2 = n + b + n + 3 by omega,
        show n + b + 1 + 1 = n + b + 2 by omega] at h
      exact h
  -- pass to the limit
  have hlim : Tendsto (fun n => |s n * Zc (N := N) β b n * (s n * Mfg β f g b n) - s n * Mf1 β f b n *
      (s n * Mg1 β g b n)| - (s n * Zc (N := N) β b n) ^ 2 * C * ρm) atTop
      (𝓝 (|κ * (κ * X) - κ * cf * (κ * cg)| - κ ^ 2 * C * ρm)) :=
    (((hz.mul hm).sub (hmf.mul hmg)).abs).sub (((hz.pow 2).mul_const C).mul_const ρm)
  have hle := le_of_tendsto' hlim (fun n => sub_nonpos.mpr (hineq n))
  have hfac : |κ * (κ * X) - κ * cf * (κ * cg)| = κ ^ 2 * |X - cf * cg| := by
    rw [show κ * (κ * X) - κ * cf * (κ * cg) = κ ^ 2 * (X - cf * cg) by ring, abs_mul,
      abs_of_pos (pow_pos hκ 2)]
  rw [hfac] at hle
  have hκ2 : 0 < κ ^ 2 := pow_pos hκ 2
  have : κ ^ 2 * |X - cf * cg| ≤ κ ^ 2 * (C * ρm) := by linarith
  exact le_of_mul_le_mul_left this hκ2

lemma pow_fix_vacuum {S : SpatialSlice} {β : ℝ} (E : PrincipalEigenpair S β) :
    ∀ m : ℕ, (transferOpNorm E ^ m) E.ψ0 = E.ψ0
  | 0 => by simp
  | m + 1 => by rw [pow_succ_apply, pow_fix_vacuum E m, transferOpNorm_fix_vacuum]

/-- **Volume-uniform strong-coupling transfer contraction** on the vectors
    `ψ₀ f − ⟨ψ₀ f, ψ₀⟩ ψ₀` (the bound is not proved on their L² closure here).
    For `N ≥ 3`, `0 < β < 1/7`, and every continuous gauge-invariant slice observable `f`,
    `φ = ψ₀ f − ⟨ψ₀ f, ψ₀⟩ ψ₀` satisfies `‖T_norm φ‖₂ ≤ 7β ‖φ‖₂`. -/
theorem strongCoupling_transfer_gap (hN : 3 ≤ N) {β : ℝ} (hβ : 0 < β) (h7 : 7 * β < 1)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N))) (hf : Continuous f)
    (hfi : IsGaugeInvariantObs (spatialTorus3D N) f) :
    l2Norm (sliceHaar (spatialTorus3D N))
        (transferOpNorm (canonicalPrincipalEigenpair (spatialTorus3D N) β)
          ((canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0 * f -
            l2Inner (sliceHaar (spatialTorus3D N))
              ((canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0 * f)
              (canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0 •
              (canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0)) ≤
      7 * β * l2Norm (sliceHaar (spatialTorus3D N))
        ((canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0 * f -
          l2Inner (sliceHaar (spatialTorus3D N))
            ((canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0 * f)
            (canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0 •
            (canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0) := by
  set E := canonicalPrincipalEigenpair (spatialTorus3D N) β
  set μ := sliceHaar (spatialTorus3D N)
  set u := E.ψ0 * f
  set c := l2Inner μ u E.ψ0
  have hA : IsL2SelfAdjoint μ (transferOpNorm E) := fun f g => transferOpNorm_selfAdjoint E f g
  refine l2Norm_apply_le_of_even_moment_decay hA (C := transferDecayConst (f : _ → ℝ) f)
    (by linarith) (fun n hn => ?_)
  obtain ⟨b, hb⟩ : ∃ b, 2 * n = b + 1 := ⟨2 * n - 1, by omega⟩
  have hdec := vacuum_matrix_element_decay hN hβ h7 f f hf hf hfi hfi b
  have hcomm : f * E.ψ0 = u := by ext x; simp [u, mul_comm]
  rw [hcomm] at hdec
  -- `⟨φ, T^m φ⟩ = ⟨u, T^m u⟩ − c²`
  have hψψ : l2Inner μ E.ψ0 E.ψ0 = 1 := by
    rw [l2Inner_self_eq_l2NormSq]; exact E.norm_sq_eq_one
  have hTu : l2Inner μ E.ψ0 ((transferOpNorm E ^ (b + 1)) u) = c := by
    rw [← l2Inner_pow_left hA, pow_fix_vacuum, l2Inner_comm]
  have hid : l2Inner μ (u - c • E.ψ0) ((transferOpNorm E ^ (b + 1)) (u - c • E.ψ0)) =
      l2Inner μ u ((transferOpNorm E ^ (b + 1)) u) - c * c := by
    rw [map_sub, map_smul, pow_fix_vacuum, l2Inner_sub_left, l2Inner_sub_right,
      l2Inner_sub_right, l2Inner_smul_left, l2Inner_smul_left, l2Inner_smul_right,
      l2Inner_smul_right, hTu, hψψ]
    ring
  rw [hb, hid]
  calc l2Inner μ u ((transferOpNorm E ^ (b + 1)) u) - c * c
      ≤ |l2Inner μ u ((transferOpNorm E ^ (b + 1)) u) - c * c| := le_abs_self _
    _ ≤ transferDecayConst (f : _ → ℝ) f * (7 * β) ^ (b + 1) := hdec

/-! ## Non-vacuity: an admissible observable with `φ ≠ 0` -/

/-- The plaquette at the origin in the `(0,1)` plane. -/
def plaq₀ (N : ℕ) [NeZero N] : (spatialTorus3D N).Plaq := ((0, 0, 0), 0)

/-- Witness observable: the plaquette trace `f₀(U) = ½ Re Tr U_{p₀}`. -/
def plaqObs (N : ℕ) [NeZero N] : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N)) where
  toFun U := halfReTr (CanonicalTransferOperatorVacuum.plaqHolonomy (spatialTorus3D N) U (plaq₀ N))
  measurable' := (continuous_halfReTr.comp (continuous_plaqHolonomy _ _)).measurable
  bounded' := ⟨1, fun _ => abs_le.mpr (halfReTr_mem_Icc _)⟩

lemma continuous_plaqObs : Continuous (plaqObs N) :=
  continuous_halfReTr.comp (continuous_plaqHolonomy _ _)

lemma plaqObs_gaugeInvariant : IsGaugeInvariantObs (spatialTorus3D N) (plaqObs N) :=
  fun g U => halfReTr_plaqHolonomy_gauge_invariant _ g U _

lemma plaqObs_one : plaqObs N (fun _ => 1) = 1 := by
  show halfReTr (_ * _ * _ * _) = 1
  simp [halfReTr_one]

/-- Configuration with the first link of `p₀` flipped to `−1` and all others `1`. -/
def flipCfg (N : ℕ) [NeZero N] : SpatialConfig (spatialTorus3D N) :=
  fun e => if e = ((0, 0, 0), 0) then su2NegOne else 1

lemma flipCfg_eq (e : (spatialTorus3D N).Edge) (h : e = ((0, 0, 0), 0)) :
    flipCfg N e = su2NegOne := by
  unfold flipCfg; rw [if_pos h]

lemma flipCfg_ne (e : (spatialTorus3D N).Edge) (h : e ≠ ((0, 0, 0), 0)) :
    flipCfg N e = 1 := by
  unfold flipCfg; rw [if_neg h]

/-- Flipping the first link of `p₀` to `−1` gives trace `−1` (needs `N ≥ 2`). -/
lemma plaqObs_flip (hN : 2 ≤ N) : plaqObs N (flipCfg N) = -1 := by
  have h10 : (0 : Fin N) + 1 ≠ 0 := by
    rw [zero_add]
    intro h; have := congrArg Fin.val h
    rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this; omega
  set S := spatialTorus3D N
  have e0 : S.p0 (plaq₀ N) = ((0, 0, 0), 0) := rfl
  have e1 : S.p1 (plaq₀ N) ≠ ((0, 0, 0), 0) := by
    intro h
    have := congrArg (fun e : S.Edge => (e.2 : Fin 3).val) h
    exact absurd this (by simp [S, spatialTorus3D, plaq₀])
  have e2 : S.p2 (plaq₀ N) ≠ ((0, 0, 0), 0) := by
    intro h
    have := congrArg (fun e : S.Edge => (e.1.2.1 : Fin N)) h
    exact h10 this
  have e3 : S.p3 (plaq₀ N) ≠ ((0, 0, 0), 0) := by
    intro h
    have := congrArg (fun e : S.Edge => (e.2 : Fin 3).val) h
    exact absurd this (by simp [S, spatialTorus3D, plaq₀])
  show halfReTr (flipCfg N (S.p0 (plaq₀ N)) * flipCfg N (S.p1 (plaq₀ N)) *
    (flipCfg N (S.p2 (plaq₀ N)))⁻¹ * (flipCfg N (S.p3 (plaq₀ N)))⁻¹) = -1
  rw [flipCfg_eq _ e0, flipCfg_ne _ e1, flipCfg_ne _ e2, flipCfg_ne _ e3, inv_one, mul_one,
    mul_one, mul_one]
  have := halfReTr_su2NegOne_mul (1 : MathIR.Bridge.CompactGroupOSInstantiation.SU2Mat)
  rw [mul_one, halfReTr_one] at this
  exact this

/-- **Non-vacuity of `strongCoupling_transfer_gap`:** for the plaquette trace `f₀`, which is
    continuous and gauge invariant, the vector `ψ₀ f₀ − ⟨ψ₀ f₀, ψ₀⟩ ψ₀` is nonzero in `L²`. -/
theorem plaqObs_vacuumOrtho_ne_zero (hN : 3 ≤ N) (β : ℝ) :
    0 < l2Norm (sliceHaar (spatialTorus3D N))
      ((canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0 * plaqObs N -
        l2Inner (sliceHaar (spatialTorus3D N))
          ((canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0 * plaqObs N)
          (canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0 •
          (canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0) := by
  set E := canonicalPrincipalEigenpair (spatialTorus3D N) β
  set μ := sliceHaar (spatialTorus3D N)
  set c := l2Inner μ (E.ψ0 * plaqObs N) E.ψ0
  set φ := E.ψ0 * plaqObs N - c • E.ψ0
  rcases (l2Norm_nonneg μ φ).lt_or_eq with h | h
  · exact h
  exfalso
  have hψc : Continuous E.ψ0 := continuous_canonicalPrincipalEigenpair_ψ0 _ β
  have hφc : Continuous (fun U => φ U) := by
    show Continuous (fun U => E.ψ0 U * plaqObs N U - c * E.ψ0 U)
    exact (hψc.mul continuous_plaqObs).sub (continuous_const.mul hψc)
  -- `∫ φ² = 0`
  have hsq : ∫ U, (φ U) ^ 2 ∂μ = 0 := by
    have := l2Norm_sq μ φ
    rw [← h] at this
    simpa [l2NormSq] using this.symm
  have hae : (fun U => (φ U) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun U => sq_nonneg _) ((φ.pow 2).integrable μ)).mp hsq
  have hzero : (fun U => (φ U) ^ 2) = 0 :=
    (hφc.pow 2).ae_eq_iff_eq μ continuous_const |>.mp hae
  have hconst : ∀ U, plaqObs N U = c := by
    intro U
    have h1 : (φ U) ^ 2 = 0 := congrFun hzero U
    have h2 : E.ψ0 U * (plaqObs N U - c) = 0 := by
      have : φ U = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h1
      have hφU : φ U = E.ψ0 U * plaqObs N U - c * E.ψ0 U := rfl
      rw [hφU] at this; linarith
    have hψpos := E.ψ0_pos U
    have := (mul_eq_zero.mp h2).resolve_left hψpos.ne'
    linarith
  have h1 := hconst (fun _ => 1)
  have h2 := hconst (flipCfg N)
  rw [plaqObs_one] at h1
  rw [plaqObs_flip (by omega)] at h2
  linarith

end

end MathIR.YM.StrongCouplingTransferGap

#print axioms MathIR.YM.StrongCouplingTransferGap.vacuum_matrix_element_decay
#print axioms MathIR.YM.StrongCouplingTransferGap.strongCoupling_transfer_gap
#print axioms MathIR.YM.StrongCouplingTransferGap.plaqObs_vacuumOrtho_ne_zero
