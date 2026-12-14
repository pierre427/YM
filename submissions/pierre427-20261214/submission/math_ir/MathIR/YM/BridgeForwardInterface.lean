/-
  MathIR/YM/BridgeForwardInterface.lean
  -------------------------------------
  Plug-in interface from slab (open-chain) decay to a transfer-operator contraction on the
  temporal-gauge 4D SU(2) Wilson theory (`leanprover/lean4:v4.32.0`, Mathlib).

  Setting.  Spatial slice `S = spatialTorus3D N` (`N ≥ 3`), coupling `β ≥ 0`, transfer operator
  `T = transferOp S β`, boundary vector `w = bdryObs β`, Perron–Frobenius eigenpair
  `E = canonicalPrincipalEigenpair S β` (vacuum `ψ₀`), `T_norm = transferOpNorm E = r₀⁻¹ T`,
  `⟨·,·⟩ = l2Inner (sliceHaar S)`.  For a bounded measurable slice observable `f` write
  `φ_f = ψ₀ f − ⟨ψ₀ f, ψ₀⟩ ψ₀`.  The open-chain elements `Zc, Mfg, Mf1, Mg1` are those of
  `StrongCouplingTransferGap`; by `SlabTransferChainBridge`/`SlabTransferDecay` they are the
  partition function and the insertion integrals of the reduced temporal-gauge slab.

  Hypothesis shapes (no rate is fixed; `q` is a parameter).
  * `OpenChainDecay β q C f g`:
      `∀ b n, |Zc·Mfg − Mf1·Mg1| ≤ Zc² · C · q^{b+1}`   (boundary depth `n` on both sides).
  * `SlabDecay β q f`:  `∃ C, ∀ a b r,`
      `|wilsonCovCan β (slab4DTemporalFixed N _ (a+b+r+3) _) (f at slice a+1) (f at slice a+b+2)|`
      `≤ C · q^{b+1}`
    (the constant may depend on `N` and `f`, not on the depths `a, r` nor the separation `b`).

  Results (all kernel-checked here).
  * `vacuum_decay_of_openChainDecay`: `OpenChainDecay β q C f g` (`0 ≤ β`) implies
      `|⟨ψ₀ f, T_norm^{b+1}(g ψ₀)⟩ − ⟨ψ₀ f, ψ₀⟩⟨ψ₀ g, ψ₀⟩| ≤ C · q^{b+1}` for every `b`.
  * `transfer_contraction_of_openChainDecay`: `OpenChainDecay β q C f f`, `0 ≤ β`, `0 ≤ q` imply
      `‖T_norm φ_f‖ ≤ q ‖φ_f‖`.
  * `openChainDecay_of_slabDecay`: `SlabDecay β q f` implies `OpenChainDecay β q C f f`.
  * `transfer_contraction_physical_of_continuous`: if `‖T_norm φ_f‖ ≤ q ‖φ_f‖` for every continuous
    gauge-invariant `f`, then `‖T_norm φ‖ ≤ q ‖φ‖` for every bounded measurable gauge-invariant
    `φ` with `⟨φ, ψ₀⟩ = 0`.
  * `transfer_gap_of_slabDecay` (headline interface): if `SlabDecay β q f` holds for every
    continuous gauge-invariant `f`, `0 ≤ β`, `0 ≤ q`, then `‖T_norm φ‖ ≤ q ‖φ‖` for every bounded
    measurable gauge-invariant `φ ⊥ ψ₀`.  If `q` does not depend on `N`, neither does the bound.
  * `strongCoupling_slabDecay` (sanity instance): the proved 7|β| < 1 slab decay is a `SlabDecay`
    with `q = 7β`; `transfer_gap_of_slabDecay` then reproduces
    `StrongCouplingTransferGapClosure.strongCoupling_transfer_gap_physical`.

  classification: conditional_reduction; Category A infrastructure (an exact reduction on the
  actual Wilson transfer operator).  It contains no estimate: the decay is the hypothesis.  Its purpose is to fix the exact form of an estimate (at any
  coupling) that yields a volume-uniform transfer gap through the existing chain
  slab → transfer chain → infinite-time limit → log-convexity.
  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - No decay estimate at any coupling; `SlabDecay` is a hypothesis.  The only instances in the
    repository are strong-coupling ones (`β < 1/7` here, `β < √2/7` in
    `BridgeForwardLipschitz.lean`).
  - Finite spatial torus for each `N`; uniformity in `N` is uniformity of `q`; no infinite-volume
    operator.  Nothing about a continuum limit.
  - Gauge-invariant sector of bounded observables with the repository's `l2Norm`.
-/
import MathIR.YM.StrongCouplingTransferGapClosure

set_option maxHeartbeats 400000
set_option autoImplicit false

open MeasureTheory Filter Topology

namespace MathIR.YM.BridgeForwardInterface

open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap
open MathIR.YM.SlabTransferChainBridge
open MathIR.YM.SlabTransferDecay
open MathIR.YM.TransferInfiniteTimeLimit
open MathIR.YM.TransferGapFromDecay
open MathIR.YM.StrongCouplingTransferGap
open MathIR.YM.StrongCouplingTransferGapClosure
open MathIR.YM.SU2WilsonConditionalExpectationOperator hiding sharedPlaqCount
open MathIR.YM.SU2WilsonTemporalGaugeUnconditionalDecay
open MathIR.YM.SU2WilsonUnconditionalCovarianceDecay hiding sweepList sweepDrop sweepList_continuous

noncomputable section

variable {N : ℕ} [NeZero N]

/-- Open-chain decay at rate `q` with constant `C` for the pair `(f, g)`, uniform in the
    boundary depth `n` and in the separation `b`. -/
def OpenChainDecay (β q C : ℝ) (f g : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N))) :
    Prop :=
  ∀ b n : ℕ, |Zc (N := N) β b n * Mfg β f g b n - Mf1 β f b n * Mg1 β g b n| ≤
    (Zc (N := N) β b n) ^ 2 * C * q ^ (b + 1)

/-- **Vacuum decay from open-chain decay.**  Rate and constant are those of the hypothesis. -/
theorem vacuum_decay_of_openChainDecay {β q C : ℝ} (hβ0 : 0 ≤ β)
    (f g : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N)))
    (hdec : OpenChainDecay β q C f g) (b : ℕ) :
    |l2Inner (sliceHaar (spatialTorus3D N)) ((canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0 * f)
        ((transferOpNorm (canonicalPrincipalEigenpair (spatialTorus3D N) β) ^ (b + 1))
          (g * (canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0)) -
      l2Inner (sliceHaar (spatialTorus3D N))
          ((canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0 * f)
          (canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0 *
        l2Inner (sliceHaar (spatialTorus3D N))
          ((canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0 * g)
          (canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0| ≤
      C * q ^ (b + 1) := by
  set E := canonicalPrincipalEigenpair (spatialTorus3D N) β
  set μ := sliceHaar (spatialTorus3D N)
  set w := bdryObs (N := N) β
  set ρm := q ^ (b + 1)
  set κ := l2Inner μ w E.ψ0 ^ 2
  set X := l2Inner μ (E.ψ0 * f) ((transferOpNorm E ^ (b + 1)) (g * E.ψ0))
  set cf := l2Inner μ (E.ψ0 * f) E.ψ0
  set cg := l2Inner μ (E.ψ0 * g) E.ψ0
  obtain ⟨Mf, hMf⟩ := f.bounded'
  obtain ⟨Mg, hMg⟩ := g.bounded'
  have hκ : 0 < κ := pow_pos (bdryObs_vacuum_overlap_pos E) 2
  set qg := gapRate (spatialTorus3D N) β
  have hq0 : 0 ≤ qg := gapRate_nonneg hβ0
  have hq1 : qg < 1 := gapRate_lt_one
  set s : ℕ → ℝ := fun n => (E.r0 ^ (n + b + n + 3))⁻¹
  have hineq : ∀ n, |s n * Zc (N := N) β b n * (s n * Mfg β f g b n) - s n * Mf1 β f b n *
      (s n * Mg1 β g b n)| ≤ (s n * Zc (N := N) β b n) ^ 2 * C * ρm := by
    intro n
    have hA := hdec b n
    have e : s n * Zc (N := N) β b n * (s n * Mfg β f g b n) -
        s n * Mf1 β f b n * (s n * Mg1 β g b n) =
        s n ^ 2 * (Zc (N := N) β b n * Mfg β f g b n - Mf1 β f b n * Mg1 β g b n) := by ring
    rw [e, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc s n ^ 2 * |Zc (N := N) β b n * Mfg β f g b n - Mf1 β f b n * Mg1 β g b n|
        ≤ s n ^ 2 * ((Zc (N := N) β b n) ^ 2 * C * ρm) :=
          mul_le_mul_of_nonneg_left hA (sq_nonneg _)
      _ = (s n * Zc (N := N) β b n) ^ 2 * C * ρm := by ring
  have hz : Tendsto (fun n => s n * Zc (N := N) β b n) atTop (𝓝 κ) := by
    have h1 := openChain_partition_tendsto hβ0 E w
    exact h1.comp (tendsto_atTop_mono (f := fun n : ℕ => n) (g := fun n => n + b + n + 3)
      (fun n => by omega) tendsto_id)
  have hm : Tendsto (fun n => s n * Mfg β f g b n) atTop (𝓝 (κ * X)) :=
    openChain_twoInsertion_tendsto hβ0 E w f g hMf hMg b
  have hpow : Tendsto (fun n : ℕ => qg ^ (b + n + 2)) atTop (𝓝 0) :=
    (tendsto_shift_pow hq0 hq1 (b + 2)).congr
      (fun n => by rw [show n + (b + 2) = b + n + 2 by omega])
  have hpow' : Tendsto (fun n : ℕ => qg ^ (n + b + 2)) atTop (𝓝 0) :=
    (tendsto_shift_pow hq0 hq1 (b + 2)).congr
      (fun n => by rw [show n + (b + 2) = n + b + 2 by omega])
  have hmf : Tendsto (fun n => s n * Mf1 β f b n) atTop (𝓝 (κ * cf)) := by
    refine tendsto_of_abs_sub_le
      (e := fun n => Mf * l2NormSq μ w * (qg ^ (n + 1) + qg ^ (b + n + 2))) ?_ (fun n => ?_)
    · simpa using ((tendsto_shift_pow hq0 hq1 1).add hpow).const_mul (Mf * l2NormSq μ w)
    · have h := openChain_oneInsertion_vacuum_limit hβ0 E w f hMf n (b + n + 1)
      rw [show n + (b + n + 1) + 2 = n + b + n + 3 by omega,
        show b + n + 1 + 1 = b + n + 2 by omega] at h
      exact h
  have hmg : Tendsto (fun n => s n * Mg1 β g b n) atTop (𝓝 (κ * cg)) := by
    refine tendsto_of_abs_sub_le
      (e := fun n => Mg * l2NormSq μ w * (qg ^ (n + b + 2) + qg ^ (n + 1))) ?_ (fun n => ?_)
    · simpa using (hpow'.add (tendsto_shift_pow hq0 hq1 1)).const_mul (Mg * l2NormSq μ w)
    · have h := openChain_oneInsertion_vacuum_limit hβ0 E w g hMg (n + b + 1) n
      rw [show n + b + 1 + n + 2 = n + b + n + 3 by omega,
        show n + b + 1 + 1 = n + b + 2 by omega] at h
      exact h
  have hlim : Tendsto (fun n => |s n * Zc (N := N) β b n * (s n * Mfg β f g b n) -
      s n * Mf1 β f b n * (s n * Mg1 β g b n)| - (s n * Zc (N := N) β b n) ^ 2 * C * ρm) atTop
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

/-- **Transfer contraction from open-chain decay** on the vector `φ_f = ψ₀ f − ⟨ψ₀ f, ψ₀⟩ ψ₀`. -/
theorem transfer_contraction_of_openChainDecay {β q C : ℝ} (hβ0 : 0 ≤ β) (hq : 0 ≤ q)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N)))
    (hdec : OpenChainDecay β q C f f) :
    l2Norm (sliceHaar (spatialTorus3D N))
        (transferOpNorm (canonicalPrincipalEigenpair (spatialTorus3D N) β)
          ((canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0 * f -
            l2Inner (sliceHaar (spatialTorus3D N))
              ((canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0 * f)
              (canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0 •
              (canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0)) ≤
      q * l2Norm (sliceHaar (spatialTorus3D N))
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
  refine l2Norm_apply_le_of_even_moment_decay hA (C := C) hq (fun n hn => ?_)
  obtain ⟨b, hb⟩ : ∃ b, 2 * n = b + 1 := ⟨2 * n - 1, by omega⟩
  have hdecv := vacuum_decay_of_openChainDecay hβ0 f f hdec b
  have hcomm : f * E.ψ0 = u := by ext x; simp [u, mul_comm]
  rw [hcomm] at hdecv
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
  exact (le_abs_self _).trans hdecv

/-- **Density closure for an arbitrary rate.**  A contraction at rate `q` on the vectors `φ_f`
    with `f` continuous and gauge invariant extends to every bounded measurable gauge-invariant
    vacuum-orthogonal observable. -/
theorem transfer_contraction_physical_of_continuous {β q : ℝ} (hq : 0 ≤ q)
    (hcont : ∀ f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N)), Continuous f →
      IsGaugeInvariantObs (spatialTorus3D N) f →
      l2Norm (sliceHaar (spatialTorus3D N))
          (transferOpNorm (canonicalPrincipalEigenpair (spatialTorus3D N) β)
            ((canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0 * f -
              l2Inner (sliceHaar (spatialTorus3D N))
                ((canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0 * f)
                (canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0 •
                (canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0)) ≤
        q * l2Norm (sliceHaar (spatialTorus3D N))
          ((canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0 * f -
            l2Inner (sliceHaar (spatialTorus3D N))
              ((canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0 * f)
              (canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0 •
              (canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0))
    (φ : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N)))
    (hφi : IsGaugeInvariantObs (spatialTorus3D N) φ)
    (hφo : l2Inner (sliceHaar (spatialTorus3D N)) φ
      (canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0 = 0) :
    l2Norm (sliceHaar (spatialTorus3D N))
        (transferOpNorm (canonicalPrincipalEigenpair (spatialTorus3D N) β) φ) ≤
      q * l2Norm (sliceHaar (spatialTorus3D N)) φ := by
  set E := canonicalPrincipalEigenpair (spatialTorus3D N) β
  set μ := sliceHaar (spatialTorus3D N)
  have hψc : Continuous E.ψ0 := continuous_canonicalPrincipalEigenpair_ψ0 _ β
  have hψi : IsGaugeInvariantObs (spatialTorus3D N) E.ψ0 :=
    canonicalPrincipalEigenpair_gaugeInvariant _ β
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hq1 : 0 < q + 1 := by linarith
  obtain ⟨h, hhc, hhi, hho, hφh⟩ :=
    exists_continuous_vacuumOrtho_approx (spatialTorus3D N) E hψc hψi φ hφi hφo
      (δ := ε / (2 * (q + 1))) (by positivity)
  set f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N)) := invPsi0 E * h
  have hfc : Continuous f := by
    show Continuous (fun U => (E.ψ0 U)⁻¹ * h U)
    exact (hψc.inv₀ fun U => (E.ψ0_pos U).ne').mul hhc
  have hfi : IsGaugeInvariantObs (spatialTorus3D N) f := by
    intro g U
    show (E.ψ0 (gaugeAct _ g U))⁻¹ * h (gaugeAct _ g U) = (E.ψ0 U)⁻¹ * h U
    rw [hψi g U, hhi g U]
  have hfg : E.ψ0 * f = h := by
    ext U
    change E.ψ0 U * ((E.ψ0 U)⁻¹ * h U) = h U
    rw [← mul_assoc, mul_inv_cancel₀ (E.ψ0_pos U).ne', one_mul]
  have hgap := hcont f hfc hfi
  rw [hfg, hho, zero_smul, sub_zero] at hgap
  have hsplit : transferOpNorm E φ = transferOpNorm E h + transferOpNorm E (φ - h) := by
    rw [← map_add, add_sub_cancel]
  have hT : l2Norm μ (transferOpNorm E (φ - h)) ≤ l2Norm μ (φ - h) :=
    transferOpNorm_l2_contraction E _
  have hh : l2Norm μ h ≤ l2Norm μ φ + l2Norm μ (φ - h) := by
    have := l2Norm_sub_le μ h φ
    rwa [l2Norm_sub_comm μ h φ] at this
  have hd0 : 0 ≤ l2Norm μ (φ - h) := l2Norm_nonneg μ _
  have hφh' : l2Norm μ (φ - h) ≤ 2 * (ε / (2 * (q + 1))) := hφh
  have hkey : (q + 1) * l2Norm μ (φ - h) ≤ ε := by
    have h1 := mul_le_mul_of_nonneg_left hφh' hq1.le
    have h2 : (q + 1) * (2 * (ε / (2 * (q + 1)))) = ε := by field_simp
    linarith
  rw [hsplit]
  calc l2Norm μ (transferOpNorm E h + transferOpNorm E (φ - h))
      ≤ l2Norm μ (transferOpNorm E h) + l2Norm μ (transferOpNorm E (φ - h)) :=
        l2Norm_add_le μ _ _
    _ ≤ q * (l2Norm μ φ + l2Norm μ (φ - h)) + l2Norm μ (φ - h) := by
        have := mul_le_mul_of_nonneg_left hh hq
        linarith
    _ = q * l2Norm μ φ + (q + 1) * l2Norm μ (φ - h) := by ring
    _ ≤ q * l2Norm μ φ + ε := by linarith

/-- Slab-level decay hypothesis for a single slice observable `f` (diagonal pair), uniform in
    the boundary depths `a, r` and in the separation `b`. -/
def SlabDecay (hN : 3 ≤ N) (β q : ℝ) (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N))) :
    Prop :=
  ∃ C : ℝ, ∀ a b r : ℕ,
    |wilsonCovCan β (slab4DTemporalFixed N hN (a + b + r + 3) (by omega))
        (liftSlice hN (a + b + r + 3) (by omega) ⟨a + 1, by omega⟩ f ∘
          embedSpatial N (a + b + r + 3))
        (liftSlice hN (a + b + r + 3) (by omega) ⟨a + b + 2, by omega⟩ f ∘
          embedSpatial N (a + b + r + 3))| ≤ C * q ^ (b + 1)

/-- Slab decay is open-chain decay (the slab covariance is `(Z·M_ff − M_f·M_f)/Z²`). -/
theorem openChainDecay_of_slabDecay (hN : 3 ≤ N) {β q : ℝ}
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N)))
    (h : SlabDecay hN β q f) : ∃ C : ℝ, OpenChainDecay β q C f f := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun b n => ?_⟩
  have hcov := slab_cov_eq_transfer hN n b n β f f
  have hdec := hC n b n
  rw [hcov] at hdec
  have hZpos : 0 < Zc (N := N) β b n := by
    show 0 < l2Inner (sliceHaar (spatialTorus3D N)) (bdryObs β)
      (((transferOp (spatialTorus3D N) β) ^ (n + b + n + 3)) (bdryObs β))
    rw [← slab_Z_eq_transfer hN n b n β]
    exact MathIR.YM.SU2PhysicalWilson.wilsonZ_pos _ _ _
  have hZ2 : 0 < (Zc (N := N) β b n) ^ 2 := by positivity
  change |(Zc (N := N) β b n * Mfg β f f b n - Mf1 β f b n * Mg1 β f b n) /
      (Zc (N := N) β b n) ^ 2| ≤ C * q ^ (b + 1) at hdec
  rw [abs_div, abs_of_pos hZ2, div_le_iff₀ hZ2] at hdec
  linarith

/-- **HEADLINE INTERFACE: volume-uniform transfer gap from slab decay.**
    If every continuous gauge-invariant slice observable has slab decay at rate `q`
    (`SlabDecay hN β q f`), with `0 ≤ β` and `0 ≤ q`, then
    `‖T_norm φ‖ ≤ q ‖φ‖` for every bounded measurable gauge-invariant `φ` with `⟨φ, ψ₀⟩ = 0`.
    The rate in the conclusion is the rate in the hypothesis; the prefactors of the
    hypothesis do not appear. -/
theorem transfer_gap_of_slabDecay (hN : 3 ≤ N) {β q : ℝ} (hβ0 : 0 ≤ β) (hq : 0 ≤ q)
    (hslab : ∀ f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N)), Continuous f →
      IsGaugeInvariantObs (spatialTorus3D N) f → SlabDecay hN β q f)
    (φ : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N)))
    (hφi : IsGaugeInvariantObs (spatialTorus3D N) φ)
    (hφo : l2Inner (sliceHaar (spatialTorus3D N)) φ
      (canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0 = 0) :
    l2Norm (sliceHaar (spatialTorus3D N))
        (transferOpNorm (canonicalPrincipalEigenpair (spatialTorus3D N) β) φ) ≤
      q * l2Norm (sliceHaar (spatialTorus3D N)) φ := by
  refine transfer_contraction_physical_of_continuous hq (fun f hf hfi => ?_) φ hφi hφo
  obtain ⟨C, hC⟩ := openChainDecay_of_slabDecay hN f (hslab f hf hfi)
  exact transfer_contraction_of_openChainDecay hβ0 hq f hC

/-- Sanity instance: the proved strong-coupling slab decay (`0 < β`, `7β < 1`) is a
    `SlabDecay` at rate `7β`. -/
theorem strongCoupling_slabDecay (hN : 3 ≤ N) {β : ℝ} (hβ : 0 < β) (h7 : 7 * β < 1)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N))) (hf : Continuous f)
    (hfi : IsGaugeInvariantObs (spatialTorus3D N) f) : SlabDecay hN β (7 * β) f := by
  refine ⟨transferDecayConst (f : SpatialConfig (spatialTorus3D N) → ℝ) f, fun a b r => ?_⟩
  have hT : 1 ≤ a + b + r + 3 := by omega
  set s : Fin (a + b + r + 3 + 1) := ⟨a + 1, by omega⟩ with hs
  set s' : Fin (a + b + r + 3 + 1) := ⟨a + b + 2, by omega⟩ with hs'
  have h := slab_lifted_cov_pow_decay hN β (abs_pos.mpr hβ.ne') (by rw [abs_of_pos hβ]; exact h7)
    f f hf hf hfi hfi a b r
  rw [abs_of_pos hβ] at h
  have hFc := liftSlice_continuous hN (a + b + r + 3) hT s f hf
  have hGc := liftSlice_continuous hN (a + b + r + 3) hT s' f hf
  have hG0 := MathIR.YM.SU2WilsonUnconditionalCovarianceDecay.globalOsc_nonneg (hGc.comp (continuous_embedSpatial N (a + b + r + 3)))
  have hF0 := Finset.sum_nonneg fun j (_ : j ∈ sliceLinks hN hT s) =>
    linkOsc_nonneg (hFc.comp (continuous_embedSpatial N (a + b + r + 3))) j
  have hGle := globalOsc_liftSlice_le hN hT s' f
  have hFle := sum_linkOsc_liftSlice_le hN hT s f
  have hCle : (1 / 4) * globalOsc (liftSlice hN (a + b + r + 3) hT s' f ∘
        embedSpatial N (a + b + r + 3)) *
      (∑ j ∈ sliceLinks hN hT s,
        linkOsc (liftSlice hN (a + b + r + 3) hT s f ∘ embedSpatial N (a + b + r + 3)) j) ≤
      transferDecayConst (f : SpatialConfig (spatialTorus3D N) → ℝ) f := by
    unfold transferDecayConst
    have := mul_le_mul hGle hFle hF0 (hG0.trans hGle)
    linarith
  have hρ0 : 0 ≤ (7 * β) ^ (b + 1) := by positivity
  exact h.trans (mul_le_mul_of_nonneg_right hCle hρ0)

end

end MathIR.YM.BridgeForwardInterface

#print axioms MathIR.YM.BridgeForwardInterface.vacuum_decay_of_openChainDecay
#print axioms MathIR.YM.BridgeForwardInterface.transfer_contraction_of_openChainDecay
#print axioms MathIR.YM.BridgeForwardInterface.transfer_contraction_physical_of_continuous
#print axioms MathIR.YM.BridgeForwardInterface.openChainDecay_of_slabDecay
#print axioms MathIR.YM.BridgeForwardInterface.transfer_gap_of_slabDecay
#print axioms MathIR.YM.BridgeForwardInterface.strongCoupling_slabDecay
