import MathIR.YM.SU2WilsonBlockAvgDirichlet

/-!
  MathIR/YM/SU2WilsonTwoSliceClusteringDirichlet.lean
  ---------------------------------------------------
  Toolchain: Lean 4.32.0 + targeted Mathlib submodules (zero `sorry`, standard axioms only).

  Wave 4 **exact two-slice off-diagonal Dirichlet expansion, volume-uniform 3D torus
  exponential-clustering sum `S_3D(μ) = ((1 + e^{-μ}) / (1 - e^{-μ}))³`, simultaneous
  two-slice `O(1 / (β |B|))` Dirichlet bound, and continuum survival wiring**:

  1. **Exact Bilinear Two-Slice Dirichlet Form & Off-Diagonal Expansion (`dirichletPairing`,
     `blockAvgPlaqVec_eq_avg_sum`, `oneStepDirichletEnergy_blockAvgPlaq_eq_doubleSum`,
     `oneStepDirichletEnergy_blockAvgPlaq_eq_diag_add_offDiag`):**
     - Defines `dirichletPairing S E u w := ⟪u, w⟫ - E.r0⁻¹ * ⟪u, physTransferOpL2 S β w⟫`
       (with `dirichletPairing S E v v = oneStepDirichletEnergy S E v`).
     - Proves `blockAvgPlaqVec S E B = (B.card : ℝ)⁻¹ • ∑ p ∈ B, smearedSinglePlaqVec S E 0 0 p`
       and the exact double-sum / diagonal + off-diagonal expansion:
         `oneStepDirichletEnergy S E (blockAvgPlaqVec S E B)
            = |B|⁻² ∑_{p ∈ B} oneStepDirichletEnergy S E (v_p)
            + |B|⁻² ∑_{p ∈ B} ∑_{q ∈ B.erase p} dirichletPairing S E (v_p) (v_q)`.

  2. **Volume-Uniform 3D Torus Exponential Sum & Finite-Range Ball Bound (`torusDist1D`,
     `torusDist3D`, `plaqDist3D`, `torusSumConst1D`, `torusSumConst3D`,
     `sum_exp_neg_mul_torusDist3D_le`, `card_torusDist3D_le`):**
     - Proves unconditionally for ALL `L ≥ 1`, ALL `x : Fin L × Fin L × Fin L`, and ALL `μ > 0`:
         `∑ y : Fin L × Fin L × Fin L, Real.exp (-μ * (torusDist3D x y : ℝ))
            ≤ torusSumConst3D μ := ((1 + Real.exp (-μ)) / (1 - Real.exp (-μ))) ^ 3`
       — completely uniform in lattice side `L` and block size `R`!
     - Proves unconditionally for ALL `L ≥ 1`, ALL `x`, and ALL `r₀ : ℕ`:
         `(Finset.univ.filter (fun y => torusDist3D x y ≤ r₀)).card ≤ (2 * r₀ + 1) ^ 3`.

  3. **Spatial Exponential Clustering & Finite-Range → Simultaneous Two-Slice `O(1 / (β |B|))`
     Dirichlet Bound & Continuum Survival Bridge:**
     - `oneStepDirichletEnergy_blockAvgPlaq_le_of_expClustering`: for any fixed-orientation
       block `B` (`|B| > 0`), if `|dirichletPairing (v p) (v q)| ≤ (C_diag / β) * exp(-μ * d(p,q))`,
       then `oneStepDirichletEnergy (blockAvgPlaqVec B) ≤ (C_diag * torusSumConst3D μ) / (β * |B|)`.
     - `exists_cubeBlock_dirichlet_le_of_offDiagExpClustering`: discharges the diagonal term
       unconditionally via Wave 3's `sum_all_singleBarePlaq_dirichlet_le` (`≤ 32 B / (3 β R³)`),
       needing ONLY off-diagonal (`p ≠ q`) decay to obtain
         `oneStepDirichletEnergy (blockAvgPlaqVec B)
            ≤ (32 * stationaryDefectEntropyBudget / 3 + C_off * (torusSumConst3D μ - 1)) / (β * R³)`.
     - `oneStepDirichletEnergy_blockAvgPlaq_le_of_finiteRange`: exact `r₀`-hop specialization
       yielding `(C_diag * (2 r₀ + 1)³) / (β * |B|)`.
     - `wilson_blockAvgPlaq_expClustering_to_continuum_decay`: wires directly into Wave 3's
       `wilson_blockAvgPlaq_susceptibility_to_continuum_decay`.

  `what_it_does_not_establish`:
  - **Gap #1 (weak-coupling off-diagonal clustering):** Proving the off-diagonal two-slice
    temporal-jump spatial decay `|⟨v_p, (I - T) v_q⟩| ≤ (C / β) * exp(-μ * d(p, q))` at weak
    coupling (without circularly assuming the mass gap `m > 0`) remains open.
  - **Gap #2 (block susceptibility growth):** Proving the physical susceptibility lower bound
    `β_k * χ_{B_k} ≥ (C_diag * torusSumConst3D μ) / (K * a_k)` at weak coupling (or constructing
    a pre-squaring smeared observable with `E_dir / Var ≤ K * a_k`) remains open.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators RealInnerProductSpace
open Filter Topology MeasureTheory Set
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.YM.SU2WilsonKLSusceptibility (centeredMark centeredMark_orth corr corr_zero)
open MathIR.YM.SU2WilsonCofinalContinuum
open MathIR.YM.SU2WilsonSlabSurvivalToContinuum
open MathIR.YM.SU2WilsonSmearedPlaquetteDirichlet
open MathIR.YM.SU2WilsonSmearedDirichletDischarge
open MathIR.YM.SU2WilsonLocalDirichletUniform
open MathIR.YM.SU2WilsonStationaryExponentialDefect (stationaryDefectEntropyBudget)
open MathIR.YM.SU2WilsonTemporalDefectBound
open MathIR.YM.SU2WilsonPlaquetteVarianceFloor
open MathIR.YM.SU2WilsonBlockAvgDirichlet

namespace MathIR.YM.SU2WilsonTwoSliceClusteringDirichlet

/-! ## 1. Bilinear two-slice Dirichlet form and exact off-diagonal expansion -/

/-- Bilinear two-slice transfer-matrix Dirichlet pairing `⟨u, (I - r0⁻¹ T) w⟩` on `physSubspace S`. -/
def dirichletPairing (S : SpatialSlice) {β : ℝ} (E : PrincipalEigenpair S β)
    (u w : physSubspace S) : ℝ :=
  ⟪u, w⟫ - E.r0⁻¹ * ⟪u, physTransferOpL2 S β w⟫

theorem dirichletPairing_self (S : SpatialSlice) {β : ℝ} (E : PrincipalEigenpair S β)
    (v : physSubspace S) :
    dirichletPairing S E v v = oneStepDirichletEnergy S E v := by
  unfold dirichletPairing oneStepDirichletEnergy corr
  simp [pow_zero, pow_one, one_mul]

theorem dirichletPairing_smul_left (S : SpatialSlice) {β : ℝ} (E : PrincipalEigenpair S β)
    (c : ℝ) (u w : physSubspace S) :
    dirichletPairing S E (c • u) w = c * dirichletPairing S E u w := by
  unfold dirichletPairing
  simp only [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_left]
  ring

theorem dirichletPairing_smul_right (S : SpatialSlice) {β : ℝ} (E : PrincipalEigenpair S β)
    (c : ℝ) (u w : physSubspace S) :
    dirichletPairing S E u (c • w) = c * dirichletPairing S E u w := by
  unfold dirichletPairing
  rw [map_smul]
  simp only [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_right]
  ring

theorem dirichletPairing_sum_left {ι : Type*} (S : SpatialSlice) {β : ℝ}
    (E : PrincipalEigenpair S β) (s : Finset ι) (u : ι → physSubspace S) (w : physSubspace S) :
    dirichletPairing S E (∑ i ∈ s, u i) w = ∑ i ∈ s, dirichletPairing S E (u i) w := by
  unfold dirichletPairing
  rw [sum_inner, sum_inner, Finset.mul_sum, ← Finset.sum_sub_distrib]

theorem dirichletPairing_sum_right {ι : Type*} (S : SpatialSlice) {β : ℝ}
    (E : PrincipalEigenpair S β) (s : Finset ι) (u : physSubspace S) (w : ι → physSubspace S) :
    dirichletPairing S E u (∑ i ∈ s, w i) = ∑ i ∈ s, dirichletPairing S E u (w i) := by
  unfold dirichletPairing
  rw [map_sum, inner_sum, inner_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]

/-- Exact linearity of `blockAvgPlaqVec`: it equals the average of the individual centered
bare single-plaquette vectors `smearedSinglePlaqVec S E 0 0 p` over `p ∈ B`. -/
theorem blockAvgPlaqVec_eq_avg_sum (S : SpatialSlice) {β : ℝ}
    (E : PrincipalEigenpair S β) (B : Finset S.Plaq) :
    blockAvgPlaqVec S E B =
      (B.card : ℝ)⁻¹ • ∑ p ∈ B, smearedSinglePlaqVec S E 0 0 p := by
  set μ := sliceHaar S
  -- First show `sliceMulPhysOp` of `blockAvgPlaqObs` equals the average of `sliceMulPhysOp` of each plaquette
  have hmul : sliceMulPhysOp S (blockAvgPlaqObs S B) (blockAvgPlaqObs_gaugeInvariant S B)
        (psi0Phys S E) =
      (B.card : ℝ)⁻¹ • ∑ p ∈ B,
        sliceMulPhysOp S (smearedSpatialPlaquetteObs S 0 0 p)
          (smearedSpatialPlaquetteObs_gaugeInvariant S 0 0 p) (psi0Phys S E) := by
    apply Subtype.ext
    apply Lp.ext
    have hcoe_sum :
        (((∑ p ∈ B,
          sliceMulPhysOp S (smearedSpatialPlaquetteObs S 0 0 p)
            (smearedSpatialPlaquetteObs_gaugeInvariant S 0 0 p) (psi0Phys S E) :
            physSubspace S) : Lp ℝ 2 μ) : SpatialConfig S → ℝ) =ᵐ[μ]
        fun U => ∑ p ∈ B, halfReTr (plaqHolonomy S U p) * E.ψ0 U := by
      rw [AddSubmonoidClass.coe_finsetSum]
      induction B using Finset.cons_induction with
      | empty =>
        simp only [Finset.sum_empty]
        filter_upwards [Lp.coeFn_zero ℝ 2 μ] with U hU
        exact hU
      | cons a s ha ih =>
        rw [Finset.sum_cons]
        have hstep : (((sliceMulPhysOp S (smearedSpatialPlaquetteObs S 0 0 a)
            (smearedSpatialPlaquetteObs_gaugeInvariant S 0 0 a) (psi0Phys S E) :
            physSubspace S) : Lp ℝ 2 μ)) =
            obsToL2 S (mulObs S (smearedSpatialPlaquetteObs S 0 0 a) E.ψ0) :=
          sliceMulOpL2_obsToL2 S (smearedSpatialPlaquetteObs S 0 0 a) E.ψ0
        let f_a : Lp ℝ 2 μ := obsToL2 S (mulObs S (smearedSpatialPlaquetteObs S 0 0 a) E.ψ0)
        let f_s : Lp ℝ 2 μ := ∑ p ∈ s,
          ((sliceMulPhysOp S (smearedSpatialPlaquetteObs S 0 0 p)
            (smearedSpatialPlaquetteObs_gaugeInvariant S 0 0 p) (psi0Phys S E) :
            physSubspace S) : Lp ℝ 2 μ)
        rw [hstep]
        filter_upwards [Lp.coeFn_add f_a f_s,
          obsToL2_coeFn_ae S (mulObs S (smearedSpatialPlaquetteObs S 0 0 a) E.ψ0), ih]
          with U hadd ha_coe hs_coe
        rw [hadd, Pi.add_apply, ha_coe, hs_coe, Finset.sum_cons]
        rfl
    have hL : (((sliceMulPhysOp S (blockAvgPlaqObs S B) (blockAvgPlaqObs_gaugeInvariant S B)
          (psi0Phys S E) : physSubspace S) : Lp ℝ 2 μ)) =
        obsToL2 S (mulObs S (blockAvgPlaqObs S B) E.ψ0) :=
      sliceMulOpL2_obsToL2 S (blockAvgPlaqObs S B) E.ψ0
    let vsum : Lp ℝ 2 μ := ((∑ p ∈ B,
      sliceMulPhysOp S (smearedSpatialPlaquetteObs S 0 0 p)
        (smearedSpatialPlaquetteObs_gaugeInvariant S 0 0 p) (psi0Phys S E) :
        physSubspace S) : Lp ℝ 2 μ)
    rw [hL, Submodule.coe_smul]
    filter_upwards [obsToL2_coeFn_ae S (mulObs S (blockAvgPlaqObs S B) E.ψ0),
      Lp.coeFn_smul ((B.card : ℝ)⁻¹) vsum, hcoe_sum] with U h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
    change ((B.card : ℝ)⁻¹ * ∑ p ∈ B, halfReTr (plaqHolonomy S U p)) * E.ψ0 U =
      (B.card : ℝ)⁻¹ * ∑ p ∈ B, halfReTr (plaqHolonomy S U p) * E.ψ0 U
    rw [mul_assoc, Finset.sum_mul]
  unfold blockAvgPlaqVec smearedSinglePlaqVec centeredMark
  dsimp only
  rw [hmul, Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_right,
    ← Submodule.coe_inner, inner_sum, Finset.sum_sub_distrib, smul_sub]
  congr 1
  rw [Finset.mul_sum, Finset.sum_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [smul_smul]

/-- **Exact two-slice double-sum expansion for `oneStepDirichletEnergy (blockAvgPlaqVec S E B)`:**
holds unconditionally on ANY `SpatialSlice S`, ANY `β`, ANY `E`, and ANY `B : Finset S.Plaq`. -/
theorem oneStepDirichletEnergy_blockAvgPlaq_eq_doubleSum (S : SpatialSlice) {β : ℝ}
    (E : PrincipalEigenpair S β) (B : Finset S.Plaq) :
    oneStepDirichletEnergy S E (blockAvgPlaqVec S E B) =
      ((B.card : ℝ) ^ 2)⁻¹ * ∑ p ∈ B, ∑ q ∈ B,
        dirichletPairing S E
          (smearedSinglePlaqVec S E 0 0 p) (smearedSinglePlaqVec S E 0 0 q) := by
  rw [← dirichletPairing_self, blockAvgPlaqVec_eq_avg_sum,
    dirichletPairing_smul_left, dirichletPairing_smul_right,
    dirichletPairing_sum_left]
  simp_rw [dirichletPairing_sum_right]
  rw [← mul_assoc, ← mul_inv, ← sq]

/-- **Exact diagonal + off-diagonal two-slice Dirichlet decomposition:**
isolates the diagonal sum (already unconditionally `≤ O(1 / (β |B|))` via Wave 3)
from the off-diagonal temporal-jump covariance sum `∑_{p ∈ B} ∑_{q ∈ B.erase p} ⟨v_p, (I - T) v_q⟩`. -/
theorem oneStepDirichletEnergy_blockAvgPlaq_eq_diag_add_offDiag (S : SpatialSlice) {β : ℝ}
    (E : PrincipalEigenpair S β) (B : Finset S.Plaq) :
    oneStepDirichletEnergy S E (blockAvgPlaqVec S E B) =
      ((B.card : ℝ) ^ 2)⁻¹ *
        (∑ p ∈ B, oneStepDirichletEnergy S E (smearedSinglePlaqVec S E 0 0 p)) +
      ((B.card : ℝ) ^ 2)⁻¹ *
        ∑ p ∈ B, ∑ q ∈ B.erase p,
          dirichletPairing S E
            (smearedSinglePlaqVec S E 0 0 p) (smearedSinglePlaqVec S E 0 0 q) := by
  rw [oneStepDirichletEnergy_blockAvgPlaq_eq_doubleSum]
  have hsplit : ∀ p ∈ B,
      ∑ q ∈ B, dirichletPairing S E
        (smearedSinglePlaqVec S E 0 0 p) (smearedSinglePlaqVec S E 0 0 q) =
      oneStepDirichletEnergy S E (smearedSinglePlaqVec S E 0 0 p) +
      ∑ q ∈ B.erase p, dirichletPairing S E
        (smearedSinglePlaqVec S E 0 0 p) (smearedSinglePlaqVec S E 0 0 q) := by
    intro p hp
    rw [← Finset.add_sum_erase B _ hp, dirichletPairing_self]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, mul_add]

/-! ## 2. 3D torus `ℓ¹` distance, volume-uniform exponential sum `S_3D(μ)`, and ball bound -/

/-- 1D cyclic distance on `Fin L`. -/
def torusDist1D {L : ℕ} (a b : Fin L) : ℕ :=
  min ((a - b : Fin L).val) ((b - a : Fin L).val)

/-- 3D torus `ℓ¹` distance on `Fin L × Fin L × Fin L`. -/
def torusDist3D {L : ℕ} (x y : Fin L × Fin L × Fin L) : ℕ :=
  torusDist1D x.1 y.1 + torusDist1D x.2.1 y.2.1 + torusDist1D x.2.2 y.2.2

/-- 3D torus `ℓ¹` distance between basepoints of two plaquettes on `spatialTorus3D L`. -/
def plaqDist3D {L : ℕ} [NeZero L] (p q : (spatialTorus3D L).Plaq) : ℕ :=
  torusDist3D p.1 q.1

theorem torusDist1D_self {L : ℕ} [NeZero L] (a : Fin L) : torusDist1D a a = 0 := by
  simp [torusDist1D]

theorem torusDist3D_self {L : ℕ} [NeZero L] (x : Fin L × Fin L × Fin L) : torusDist3D x x = 0 := by
  simp [torusDist3D, torusDist1D_self]

theorem plaqDist3D_self {L : ℕ} [NeZero L] (p : (spatialTorus3D L).Plaq) :
    plaqDist3D p p = 0 :=
  torusDist3D_self p.1

/-- Closed-form volume-uniform 1D torus exponential sum constant `(1 + e^{-μ}) / (1 - e^{-μ})`. -/
def torusSumConst1D (μ : ℝ) : ℝ :=
  (1 + Real.exp (-μ)) / (1 - Real.exp (-μ))

/-- Closed-form volume-uniform 3D torus exponential sum constant `((1 + e^{-μ}) / (1 - e^{-μ}))³`. -/
def torusSumConst3D (μ : ℝ) : ℝ :=
  (torusSumConst1D μ) ^ 3

theorem torusSumConst1D_ge_one {μ : ℝ} (hμ : 0 < μ) : 1 ≤ torusSumConst1D μ := by
  have hexp_lt : Real.exp (-μ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hμ)
  have hexp_pos : 0 < Real.exp (-μ) := Real.exp_pos (-μ)
  unfold torusSumConst1D
  rw [one_le_div (sub_pos.mpr hexp_lt)]
  linarith

theorem torusSumConst3D_ge_one {μ : ℝ} (hμ : 0 < μ) : 1 ≤ torusSumConst3D μ := by
  unfold torusSumConst3D
  have h1 := torusSumConst1D_ge_one hμ
  nlinarith [sq_nonneg (torusSumConst1D μ)]

/-- Unconditional volume-uniform 1D torus geometric sum bound:
for ALL `L ≥ 1`, ALL `a : Fin L`, and ALL `μ > 0`,
  `∑ b : Fin L, exp (-μ * torusDist1D a b) ≤ (1 + exp (-μ)) / (1 - exp (-μ))`. -/
theorem sum_exp_neg_mul_torusDist1D_le {L : ℕ} [NeZero L] (a : Fin L) {μ : ℝ} (hμ : 0 < μ) :
    ∑ b : Fin L, Real.exp (-μ * (torusDist1D a b : ℝ)) ≤ torusSumConst1D μ := by
  -- Reindex by `c = b - a`
  have hshift : ∑ b : Fin L, Real.exp (-μ * (torusDist1D a b : ℝ)) =
      ∑ c : Fin L, Real.exp (-μ * ((min c.val ((-c : Fin L).val) : ℕ) : ℝ)) := by
    let e : Fin L ≃ Fin L := Equiv.addRight a
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 2
    have h1 : (a - (c + a) : Fin L) = -c := by abel
    have h2 : ((c + a) - a : Fin L) = c := add_sub_cancel_right c a
    dsimp [e, torusDist1D]
    rw [h1, h2, min_comm]
  rw [hshift]
  set r := Real.exp (-μ)
  have hr_pos : 0 < r := Real.exp_pos (-μ)
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hμ)
  have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt
  -- Each `c : Fin L` satisfies `exp (-μ * min c (-c)) ≤ (if c = 0 then 1 else r ^ c.val + r ^ (-c).val)`
  have hpt : ∀ c : Fin L,
      Real.exp (-μ * ((min c.val ((-c : Fin L).val) : ℕ) : ℝ)) ≤
        if c = 0 then 1 else r ^ c.val + r ^ ((-c : Fin L).val) := by
    intro c
    split_ifs with hc
    · subst hc; simp
    · have hexp_pow : ∀ n : ℕ, Real.exp (-μ * (n : ℝ)) = r ^ n := fun n => by
        rw [mul_comm, ← Real.exp_nat_mul]
      by_cases hle : c.val ≤ (-c : Fin L).val
      · rw [min_eq_left hle, hexp_pow]
        linarith [pow_nonneg hr_pos.le ((-c : Fin L).val)]
      · rw [min_eq_right (le_of_not_ge hle), hexp_pow]
        linarith [pow_nonneg hr_pos.le c.val]
  have hsum_le : ∑ c : Fin L, Real.exp (-μ * ((min c.val ((-c : Fin L).val) : ℕ) : ℝ)) ≤
      1 + 2 * ∑ c ∈ Finset.univ.erase (0 : Fin L), r ^ c.val := by
    have h1 := Finset.sum_le_sum fun c (_ : c ∈ (Finset.univ : Finset (Fin L))) => hpt c
    rw [← Finset.add_sum_erase Finset.univ
      (fun c : Fin L => if c = 0 then (1 : ℝ) else r ^ c.val + r ^ ((-c : Fin L).val))
      (Finset.mem_univ (0 : Fin L)), if_pos rfl] at h1
    have h2 : ∑ c ∈ Finset.univ.erase (0 : Fin L),
          (if c = 0 then (1 : ℝ) else r ^ c.val + r ^ ((-c : Fin L).val)) =
        (∑ c ∈ Finset.univ.erase (0 : Fin L), r ^ c.val) +
        ∑ c ∈ Finset.univ.erase (0 : Fin L), r ^ ((-c : Fin L).val) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c hc => ?_
      simp [(Finset.mem_erase.mp hc).1]
    have hneg : ∑ c ∈ Finset.univ.erase (0 : Fin L), r ^ ((-c : Fin L).val) =
        ∑ c ∈ Finset.univ.erase (0 : Fin L), r ^ c.val := by
      refine Finset.sum_bij (fun c _ => -c) ?_ ?_ ?_ ?_
      · intro c hc
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc ⊢
        exact neg_ne_zero.mpr hc
      · intro a _ b _ h; exact neg_inj.mp h
      · intro c hc
        refine ⟨-c, ?_, neg_neg c⟩
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc ⊢
        exact neg_ne_zero.mpr hc
      · intro c _; rfl
    rw [h2, hneg] at h1
    linarith
  -- Bound `∑ c ∈ univ.erase 0, r ^ c.val ≤ r / (1 - r)` via finite geometric sum
  have hgeom : ∑ c ∈ Finset.univ.erase (0 : Fin L), r ^ c.val ≤ r / (1 - r) := by
    have hfin : ∑ c ∈ Finset.univ.erase (0 : Fin L), r ^ c.val =
        (∑ k ∈ Finset.range L, r ^ k) - 1 := by
      have htot : ∑ c : Fin L, r ^ c.val = ∑ k ∈ Finset.range L, r ^ k := Fin.sum_univ_eq_sum_range _ L
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin L))] at htot
      simp only [Fin.val_zero, pow_zero] at htot
      linarith
    rw [hfin, geom_sum_eq hr_lt.ne]
    have hrL : 0 ≤ r ^ L := pow_nonneg hr_pos.le L
    have hnum : (r ^ L - 1) / (r - 1) = (1 - r ^ L) / (1 - r) := by
      have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr_lt.ne
      have hne' : 1 - r ≠ 0 := h1mr.ne'
      field_simp [hne, hne']
      ring
    rw [hnum, sub_le_iff_le_add]
    have hadd : r / (1 - r) + 1 = 1 / (1 - r) := by
      field_simp [h1mr.ne']
      ring
    rw [hadd]
    exact div_le_div_of_nonneg_right (by linarith) h1mr.le
  calc ∑ c : Fin L, Real.exp (-μ * ((min c.val ((-c : Fin L).val) : ℕ) : ℝ))
      ≤ 1 + 2 * ∑ c ∈ Finset.univ.erase (0 : Fin L), r ^ c.val := hsum_le
    _ ≤ 1 + 2 * (r / (1 - r)) := by linarith
    _ = torusSumConst1D μ := by
        unfold torusSumConst1D
        have h1mr' : 1 - Real.exp (-μ) ≠ 0 := h1mr.ne'
        dsimp only [r]
        field_simp [h1mr']
        ring

/-- Unconditional volume-uniform 3D torus exponential sum bound:
for ALL `L ≥ 1`, ALL `x : Fin L × Fin L × Fin L`, and ALL `μ > 0`,
  `∑ y, exp (-μ * torusDist3D x y) ≤ torusSumConst3D μ`. -/
theorem sum_exp_neg_mul_torusDist3D_le {L : ℕ} [NeZero L]
    (x : Fin L × Fin L × Fin L) {μ : ℝ} (hμ : 0 < μ) :
    ∑ y : Fin L × Fin L × Fin L, Real.exp (-μ * (torusDist3D x y : ℝ)) ≤
      torusSumConst3D μ := by
  have hfact : ∑ y : Fin L × Fin L × Fin L, Real.exp (-μ * (torusDist3D x y : ℝ)) =
      (∑ y1 : Fin L, Real.exp (-μ * (torusDist1D x.1 y1 : ℝ))) *
      ((∑ y2 : Fin L, Real.exp (-μ * (torusDist1D x.2.1 y2 : ℝ))) *
       (∑ y3 : Fin L, Real.exp (-μ * (torusDist1D x.2.2 y3 : ℝ)))) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hpt : ∀ (y1 y2 y3 : Fin L),
        Real.exp (-μ * (torusDist3D x (y1, y2, y3) : ℝ)) =
        Real.exp (-μ * (torusDist1D x.1 y1 : ℝ)) *
          (Real.exp (-μ * (torusDist1D x.2.1 y2 : ℝ)) *
           Real.exp (-μ * (torusDist1D x.2.2 y3 : ℝ))) := fun y1 y2 y3 => by
      unfold torusDist3D
      push_cast
      rw [mul_add, mul_add, Real.exp_add, Real.exp_add, mul_assoc]
    simp_rw [hpt, ← Finset.mul_sum]
    rw [← Finset.sum_mul]
    congr 1
    exact (Finset.sum_mul _ _ _).symm
  rw [hfact]
  have h1 := sum_exp_neg_mul_torusDist1D_le x.1 hμ
  have h2 := sum_exp_neg_mul_torusDist1D_le x.2.1 hμ
  have h3 := sum_exp_neg_mul_torusDist1D_le x.2.2 hμ
  have h1nn : 0 ≤ ∑ y1 : Fin L, Real.exp (-μ * (torusDist1D x.1 y1 : ℝ)) :=
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have h2nn : 0 ≤ ∑ y2 : Fin L, Real.exp (-μ * (torusDist1D x.2.1 y2 : ℝ)) :=
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have h3nn : 0 ≤ ∑ y3 : Fin L, Real.exp (-μ * (torusDist1D x.2.2 y3 : ℝ)) :=
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hc_nn : 0 ≤ torusSumConst1D μ := zero_le_one.trans (torusSumConst1D_ge_one hμ)
  unfold torusSumConst3D
  calc (∑ y1 : Fin L, Real.exp (-μ * (torusDist1D x.1 y1 : ℝ))) *
        ((∑ y2 : Fin L, Real.exp (-μ * (torusDist1D x.2.1 y2 : ℝ))) *
         (∑ y3 : Fin L, Real.exp (-μ * (torusDist1D x.2.2 y3 : ℝ))))
      ≤ torusSumConst1D μ * (torusSumConst1D μ * torusSumConst1D μ) :=
        mul_le_mul h1 (mul_le_mul h2 h3 h3nn hc_nn) (mul_nonneg h2nn h3nn) hc_nn
    _ = (torusSumConst1D μ) ^ 3 := by ring

/-- Fixed-orientation block exponential sum bound: for ANY fixed-orientation block `B`
(`∀ q ∈ B, q.2 = d`) and ANY `p : (spatialTorus3D L).Plaq`,
  `∑ q ∈ B, exp (-μ * plaqDist3D p q) ≤ torusSumConst3D μ`. -/
theorem sum_fixedOrient_exp_neg_mul_plaqDist3D_le {L : ℕ} [NeZero L]
    {d : Fin 3} (B : Finset (spatialTorus3D L).Plaq) (hB : ∀ q ∈ B, q.2 = d)
    (p : (spatialTorus3D L).Plaq) {μ : ℝ} (hμ : 0 < μ) :
    ∑ q ∈ B, Real.exp (-μ * (plaqDist3D p q : ℝ)) ≤ torusSumConst3D μ := by
  have hsub : B ⊆ Finset.univ.image (fun y : Fin L × Fin L × Fin L => (y, d)) := by
    intro q hq
    exact Finset.mem_image.mpr ⟨q.1, Finset.mem_univ _, Prod.ext rfl (hB q hq).symm⟩
  calc ∑ q ∈ B, Real.exp (-μ * (plaqDist3D p q : ℝ))
      ≤ ∑ q ∈ Finset.univ.image (fun y : Fin L × Fin L × Fin L => (y, d)),
          Real.exp (-μ * (plaqDist3D p q : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
    _ = ∑ y : Fin L × Fin L × Fin L, Real.exp (-μ * (torusDist3D p.1 y : ℝ)) := by
        rw [Finset.sum_image fun a _ b _ h => congrArg Prod.fst h]
        rfl
    _ ≤ torusSumConst3D μ := sum_exp_neg_mul_torusDist3D_le p.1 hμ

/-- 1D torus ball cardinality bound: for ALL `L ≥ 1`, `a : Fin L`, `r₀ : ℕ`,
`card {b : Fin L | torusDist1D a b ≤ r₀} ≤ 2 * r₀ + 1`. -/
theorem card_torusDist1D_le {L : ℕ} [NeZero L] (a : Fin L) (r₀ : ℕ) :
    (Finset.univ.filter fun b : Fin L => torusDist1D a b ≤ r₀).card ≤ 2 * r₀ + 1 := by
  let S_pos : Finset (Fin L) := (Finset.range (r₀ + 1)).image (fun k => a + Fin.ofNat L k)
  let S_neg : Finset (Fin L) := (Finset.range r₀).image (fun k => a - Fin.ofNat L (k + 1))
  have hsub : (Finset.univ.filter fun b : Fin L => torusDist1D a b ≤ r₀) ⊆ S_pos ∪ S_neg := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, torusDist1D, min_le_iff] at hb
    rcases hb with h1 | h2
    · -- `(a - b).val ≤ r₀`, so `b = a - (a - b)`
      by_cases h0 : (a - b : Fin L).val = 0
      · apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ r₀), ?_⟩
        have hab : a - b = 0 := Fin.ext h0
        have hba : b = a := (sub_eq_zero.mp hab).symm
        subst hba; simp
      · apply Finset.mem_union_right
        have hpos : 1 ≤ (a - b : Fin L).val := Nat.pos_of_ne_zero h0
        refine Finset.mem_image.mpr
          ⟨(a - b : Fin L).val - 1, Finset.mem_range.mpr (by omega), ?_⟩
        have hk : (a - b : Fin L).val - 1 + 1 = (a - b : Fin L).val := Nat.sub_add_cancel hpos
        rw [hk]
        have hof : Fin.ofNat L (a - b : Fin L).val = a - b := Fin.ext (by simp)
        rw [hof]; abel
    · -- `(b - a).val ≤ r₀`, so `b = a + (b - a)`
      apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨(b - a : Fin L).val, Finset.mem_range.mpr (by omega), ?_⟩
      have hof : Fin.ofNat L (b - a : Fin L).val = b - a := Fin.ext (by simp)
      rw [hof]; abel
  calc (Finset.univ.filter fun b : Fin L => torusDist1D a b ≤ r₀).card
      ≤ (S_pos ∪ S_neg).card := Finset.card_le_card hsub
    _ ≤ S_pos.card + S_neg.card := Finset.card_union_le _ _
    _ ≤ (Finset.range (r₀ + 1)).card + (Finset.range r₀).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * r₀ + 1 := by simp only [Finset.card_range]; omega

/-- 3D torus `ℓ¹`-ball cardinality bound: for ALL `L ≥ 1`, `x`, `r₀ : ℕ`,
`card {y | torusDist3D x y ≤ r₀} ≤ (2 * r₀ + 1) ^ 3`. -/
theorem card_torusDist3D_le {L : ℕ} [NeZero L] (x : Fin L × Fin L × Fin L) (r₀ : ℕ) :
    (Finset.univ.filter fun y : Fin L × Fin L × Fin L => torusDist3D x y ≤ r₀).card ≤
      (2 * r₀ + 1) ^ 3 := by
  let B1 := Finset.univ.filter fun y1 : Fin L => torusDist1D x.1 y1 ≤ r₀
  let B2 := Finset.univ.filter fun y2 : Fin L => torusDist1D x.2.1 y2 ≤ r₀
  let B3 := Finset.univ.filter fun y3 : Fin L => torusDist1D x.2.2 y3 ≤ r₀
  have hsub : (Finset.univ.filter fun y : Fin L × Fin L × Fin L => torusDist3D x y ≤ r₀) ⊆
      B1 ×ˢ (B2 ×ˢ B3) := by
    intro ⟨y1, y2, y3⟩ hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, torusDist3D] at hy
    simp only [Finset.mem_product, B1, B2, B3, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by omega, by omega, by omega⟩
  calc (Finset.univ.filter fun y : Fin L × Fin L × Fin L => torusDist3D x y ≤ r₀).card
      ≤ (B1 ×ˢ (B2 ×ˢ B3)).card := Finset.card_le_card hsub
    _ = B1.card * (B2.card * B3.card) := by simp [Finset.card_product]
    _ ≤ (2 * r₀ + 1) * ((2 * r₀ + 1) * (2 * r₀ + 1)) :=
        Nat.mul_le_mul (card_torusDist1D_le x.1 r₀)
          (Nat.mul_le_mul (card_torusDist1D_le x.2.1 r₀) (card_torusDist1D_le x.2.2 r₀))
    _ = (2 * r₀ + 1) ^ 3 := by ring

/-! ## 3. Spatial clustering → simultaneous two-slice `O(1 / (β |B|))` bound & continuum bridge -/

/-- **Simultaneous two-slice `O(1 / (β |B|))` Dirichlet energy bound from spatial exponential
clustering:** for ANY `L ≥ 1`, ANY `β > 0`, ANY `μ > 0`, ANY `0 ≤ C_diag`, and ANY nonempty
fixed-orientation block `B`, if the two-slice Dirichlet pairing decays exponentially in
`plaqDist3D`, then
  `oneStepDirichletEnergy _ E (blockAvgPlaqVec _ E B) ≤ (C_diag * torusSumConst3D μ) / (β * |B|)`. -/
theorem oneStepDirichletEnergy_blockAvgPlaq_le_of_expClustering
    {L : ℕ} [NeZero L] {β μ C_diag : ℝ} (hβ : 0 < β) (hμ : 0 < μ) (hC : 0 ≤ C_diag)
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    {d : Fin 3} (B : Finset (spatialTorus3D L).Plaq) (hBne : 0 < B.card)
    (hB : ∀ q ∈ B, q.2 = d)
    (hClust : ∀ p ∈ B, ∀ q ∈ B,
      |dirichletPairing (spatialTorus3D L) E
        (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 p)
        (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 q)| ≤
      (C_diag / β) * Real.exp (-μ * (plaqDist3D p q : ℝ))) :
    oneStepDirichletEnergy (spatialTorus3D L) E (blockAvgPlaqVec (spatialTorus3D L) E B) ≤
      (C_diag * torusSumConst3D μ) / (β * (B.card : ℝ)) := by
  have hcard : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hBne
  rw [oneStepDirichletEnergy_blockAvgPlaq_eq_doubleSum]
  have hrow : ∀ p ∈ B,
      ∑ q ∈ B, dirichletPairing (spatialTorus3D L) E
        (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 p)
        (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 q) ≤
      (C_diag / β) * torusSumConst3D μ := by
    intro p hp
    calc ∑ q ∈ B, dirichletPairing (spatialTorus3D L) E
          (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 p)
          (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 q)
        ≤ ∑ q ∈ B, (C_diag / β) * Real.exp (-μ * (plaqDist3D p q : ℝ)) :=
          Finset.sum_le_sum fun q hq => (le_abs_self _).trans (hClust p hp q hq)
      _ = (C_diag / β) * ∑ q ∈ B, Real.exp (-μ * (plaqDist3D p q : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (C_diag / β) * torusSumConst3D μ :=
          mul_le_mul_of_nonneg_left (sum_fixedOrient_exp_neg_mul_plaqDist3D_le B hB p hμ)
            (div_nonneg hC hβ.le)
  calc ((B.card : ℝ) ^ 2)⁻¹ * ∑ p ∈ B, ∑ q ∈ B,
        dirichletPairing (spatialTorus3D L) E
          (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 p)
          (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 q)
      ≤ ((B.card : ℝ) ^ 2)⁻¹ * ∑ _p ∈ B, ((C_diag / β) * torusSumConst3D μ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hrow) (inv_nonneg.mpr (sq_nonneg _))
    _ = ((B.card : ℝ) ^ 2)⁻¹ * ((B.card : ℝ) * ((C_diag / β) * torusSumConst3D μ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (C_diag * torusSumConst3D μ) / (β * (B.card : ℝ)) := by
        field_simp [hβ.ne', hcard.ne']

/-- **Diagonal-discharged off-diagonal exponential clustering bound:**
discharges the diagonal sum unconditionally via Wave 3's `sum_all_singleBarePlaq_dirichlet_le`
(`≤ 32 * stationaryDefectEntropyBudget / (3 * β * R³)`), requiring ONLY off-diagonal (`p ≠ q`)
spatial exponential decay on a cube block `B = fixedOrientCubeBlock L R d x₀`! -/
theorem exists_cubeBlock_dirichlet_le_of_offDiagExpClustering
    {L R : ℕ} [NeZero L] (hR1 : 1 ≤ R) (hRL : R ≤ L)
    {β μ C_off : ℝ} (hβ : 1 ≤ β) (hμ : 0 < μ) (hC : 0 ≤ C_off)
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (hOff : ∀ (p q : (spatialTorus3D L).Plaq), p ≠ q →
      |dirichletPairing (spatialTorus3D L) E
        (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 p)
        (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 q)| ≤
      (C_off / β) * Real.exp (-μ * (plaqDist3D p q : ℝ))) :
    ∃ (d : Fin 3) (x₀ : Fin L × Fin L × Fin L),
      let B := fixedOrientCubeBlock L R d x₀
      B.card = R ^ 3 ∧
      oneStepDirichletEnergy (spatialTorus3D L) E (blockAvgPlaqVec (spatialTorus3D L) E B) ≤
        (32 * stationaryDefectEntropyBudget / 3 + C_off * (torusSumConst3D μ - 1)) /
          (β * (R : ℝ) ^ 3) := by
  let S := spatialTorus3D L
  have hβpos : 0 < β := zero_lt_one.trans_le hβ
  have hRpos : (0 : ℝ) < (R : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (by omega)) 3
  let g : S.Plaq → ℝ := fun p => oneStepDirichletEnergy S E (smearedSinglePlaqVec S E 0 0 p)
  -- Pick orientation `d : Fin 3` with `∑ x, g (x, d) ≤ (32 B / (3 β)) * L³`
  have hex_d : ∃ d : Fin 3,
      ∑ x : Fin L × Fin L × Fin L, g (x, d) ≤
        ((32 * stationaryDefectEntropyBudget) / (3 * β)) * (L : ℝ) ^ 3 := by
    by_contra h
    push Not at h
    have hlt : ∑ _d : Fin 3, ((32 * stationaryDefectEntropyBudget) / (3 * β)) * (L : ℝ) ^ 3 <
        ∑ d : Fin 3, ∑ x : Fin L × Fin L × Fin L, g (x, d) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun d _ => h d
    have hprod : ∑ d : Fin 3, ∑ x : Fin L × Fin L × Fin L, g (x, d) = ∑ p : S.Plaq, g p := by
      rw [Finset.sum_comm]
      exact (Fintype.sum_prod_type g).symm
    rw [hprod, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    have hall := sum_all_singleBarePlaq_dirichlet_le hβ E
    have h3 : (3 : ℝ) * (((32 * stationaryDefectEntropyBudget) / (3 * β)) * (L : ℝ) ^ 3) =
        (32 * stationaryDefectEntropyBudget / β) * (L : ℝ) ^ 3 := by
      field_simp [hβpos.ne']
    linarith
  obtain ⟨d, hd⟩ := hex_d
  -- Pick basepoint `x₀` with `∑ p ∈ B(x₀), g p ≤ (32 B / (3 β)) * R³`
  have hsum_trans : ∑ x₀ : Fin L × Fin L × Fin L,
      ∑ p ∈ fixedOrientCubeBlock L R d x₀, g p ≤
      (R : ℝ) ^ 3 * (((32 * stationaryDefectEntropyBudget) / (3 * β)) * (L : ℝ) ^ 3) := by
    have hinner : ∀ x₀ : Fin L × Fin L × Fin L,
        ∑ p ∈ fixedOrientCubeBlock L R d x₀, g p =
        ∑ t ∈ ((Finset.range R ×ˢ Finset.range R) ×ˢ Finset.range R),
          g ((x₀.1 + Fin.ofNat L t.1.1, x₀.2.1 + Fin.ofNat L t.1.2, x₀.2.2 + Fin.ofNat L t.2), d) := by
      intro x₀
      unfold fixedOrientCubeBlock
      refine Finset.sum_image ?_
      intro ⟨⟨a1, a2⟩, a3⟩ ha ⟨⟨b1, b2⟩, b3⟩ hb heq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at ha hb
      have hmod : ∀ {u v : ℕ}, u < R → v < R → Fin.ofNat L u = Fin.ofNat L v → u = v := by
        intro u v hu hv huv
        have hval := congrArg Fin.val huv
        simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (hu.trans_le hRL),
          Nat.mod_eq_of_lt (hv.trans_le hRL)] at hval
        exact hval
      have ha1 := hmod ha.1.1 hb.1.1 (add_left_cancel (congrArg (fun p : S.Plaq => p.1.1) heq))
      have ha2 := hmod ha.1.2 hb.1.2 (add_left_cancel (congrArg (fun p : S.Plaq => p.1.2.1) heq))
      have ha3 := hmod ha.2 hb.2 (add_left_cancel (congrArg (fun p : S.Plaq => p.1.2.2) heq))
      subst ha1; subst ha2; subst ha3; rfl
    simp_rw [hinner]
    rw [Finset.sum_comm]
    have hshift : ∀ t : (ℕ × ℕ) × ℕ,
        ∑ x₀ : Fin L × Fin L × Fin L,
          g ((x₀.1 + Fin.ofNat L t.1.1, x₀.2.1 + Fin.ofNat L t.1.2, x₀.2.2 + Fin.ofNat L t.2), d) =
        ∑ x : Fin L × Fin L × Fin L, g (x, d) := fun t => by
      let e : (Fin L × Fin L × Fin L) ≃ (Fin L × Fin L × Fin L) :=
        (Equiv.addRight (Fin.ofNat L t.1.1)).prodCongr
          ((Equiv.addRight (Fin.ofNat L t.1.2)).prodCongr (Equiv.addRight (Fin.ofNat L t.2)))
      exact Equiv.sum_comp e (fun x => g (x, d))
    simp_rw [hshift, Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul]
    push_cast
    have hr3 : (R : ℝ) * (R : ℝ) * (R : ℝ) = (R : ℝ) ^ 3 := by ring
    rw [hr3]
    exact mul_le_mul_of_nonneg_left hd hRpos.le
  have hex_x : ∃ x₀ : Fin L × Fin L × Fin L,
      ∑ p ∈ fixedOrientCubeBlock L R d x₀, g p ≤
        ((32 * stationaryDefectEntropyBudget) / (3 * β)) * (R : ℝ) ^ 3 := by
    by_contra h
    push Not at h
    have hlt : ∑ _x₀ : Fin L × Fin L × Fin L,
        (((32 * stationaryDefectEntropyBudget) / (3 * β)) * (R : ℝ) ^ 3) <
        ∑ x₀ : Fin L × Fin L × Fin L, ∑ p ∈ fixedOrientCubeBlock L R d x₀, g p :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x₀ _ => h x₀
    have hcard : (Fintype.card (Fin L × Fin L × Fin L) : ℝ) = (L : ℝ) ^ 3 := by
      simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hlt
    linarith
  obtain ⟨x₀, hx₀⟩ := hex_x
  refine ⟨d, x₀, fixedOrientCubeBlock_card hRL d x₀, ?_⟩
  let B := fixedOrientCubeBlock L R d x₀
  have hcardB : (B.card : ℝ) = (R : ℝ) ^ 3 := by
    exact_mod_cast fixedOrientCubeBlock_card hRL d x₀
  rw [oneStepDirichletEnergy_blockAvgPlaq_eq_diag_add_offDiag, hcardB]
  -- Off-diagonal sum per row `p ∈ B`: `∑ q ∈ B.erase p, exp(-μ d(p,q)) ≤ torusSumConst3D μ - 1`
  have hoff_row : ∀ p ∈ B,
      ∑ q ∈ B.erase p, dirichletPairing S E
        (smearedSinglePlaqVec S E 0 0 p) (smearedSinglePlaqVec S E 0 0 q) ≤
      (C_off / β) * (torusSumConst3D μ - 1) := by
    intro p hp
    have hsum_er : ∑ q ∈ B.erase p, Real.exp (-μ * (plaqDist3D p q : ℝ)) ≤
        torusSumConst3D μ - 1 := by
      have htot := sum_fixedOrient_exp_neg_mul_plaqDist3D_le B
        (fun q hq => fixedOrientCubeBlock_orient d x₀ hq) p hμ
      rw [← Finset.add_sum_erase B _ hp, plaqDist3D_self] at htot
      simp only [Nat.cast_zero, mul_zero, Real.exp_zero] at htot
      linarith
    calc ∑ q ∈ B.erase p, dirichletPairing S E
          (smearedSinglePlaqVec S E 0 0 p) (smearedSinglePlaqVec S E 0 0 q)
        ≤ ∑ q ∈ B.erase p, (C_off / β) * Real.exp (-μ * (plaqDist3D p q : ℝ)) :=
          Finset.sum_le_sum fun q hq =>
            (le_abs_self _).trans (hOff p q (Ne.symm (Finset.mem_erase.mp hq).1))
      _ = (C_off / β) * ∑ q ∈ B.erase p, Real.exp (-μ * (plaqDist3D p q : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (C_off / β) * (torusSumConst3D μ - 1) :=
          mul_le_mul_of_nonneg_left hsum_er (div_nonneg hC hβpos.le)
  have hoff_tot : ∑ p ∈ B, ∑ q ∈ B.erase p, dirichletPairing S E
        (smearedSinglePlaqVec S E 0 0 p) (smearedSinglePlaqVec S E 0 0 q) ≤
      (R : ℝ) ^ 3 * ((C_off / β) * (torusSumConst3D μ - 1)) := by
    calc ∑ p ∈ B, ∑ q ∈ B.erase p, dirichletPairing S E
          (smearedSinglePlaqVec S E 0 0 p) (smearedSinglePlaqVec S E 0 0 q)
        ≤ ∑ _p ∈ B, ((C_off / β) * (torusSumConst3D μ - 1)) := Finset.sum_le_sum hoff_row
      _ = (R : ℝ) ^ 3 * ((C_off / β) * (torusSumConst3D μ - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcardB]
  calc (((R : ℝ) ^ 3) ^ 2)⁻¹ * ∑ p ∈ B, g p +
        (((R : ℝ) ^ 3) ^ 2)⁻¹ * ∑ p ∈ B, ∑ q ∈ B.erase p,
          dirichletPairing S E (smearedSinglePlaqVec S E 0 0 p) (smearedSinglePlaqVec S E 0 0 q)
      ≤ (((R : ℝ) ^ 3) ^ 2)⁻¹ * (((32 * stationaryDefectEntropyBudget) / (3 * β)) * (R : ℝ) ^ 3) +
        (((R : ℝ) ^ 3) ^ 2)⁻¹ * ((R : ℝ) ^ 3 * ((C_off / β) * (torusSumConst3D μ - 1))) :=
        add_le_add (mul_le_mul_of_nonneg_left hx₀ (inv_nonneg.mpr (sq_nonneg _)))
          (mul_le_mul_of_nonneg_left hoff_tot (inv_nonneg.mpr (sq_nonneg _)))
    _ = (32 * stationaryDefectEntropyBudget / 3 + C_off * (torusSumConst3D μ - 1)) /
          (β * (R : ℝ) ^ 3) := by
        field_simp [hβpos.ne', hRpos.ne']

/-- **Exact finite-range (`r₀`-hop) specialization:**
if `dirichletPairing (v p) (v q) = 0` whenever `r₀ < plaqDist3D p q`, and
`|dirichletPairing (v p) (v q)| ≤ C_diag / β` for `plaqDist3D p q ≤ r₀`, then for any
nonempty fixed-orientation block `B`,
  `oneStepDirichletEnergy _ E (blockAvgPlaqVec _ E B) ≤ (C_diag * (2 * r₀ + 1)³) / (β * |B|)`. -/
theorem oneStepDirichletEnergy_blockAvgPlaq_le_of_finiteRange
    {L : ℕ} [NeZero L] {β C_diag : ℝ} (hβ : 0 < β) (hC : 0 ≤ C_diag)
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    {d : Fin 3} (B : Finset (spatialTorus3D L).Plaq) (hBne : 0 < B.card)
    (hB : ∀ q ∈ B, q.2 = d) (r₀ : ℕ)
    (hZero : ∀ p ∈ B, ∀ q ∈ B, r₀ < plaqDist3D p q →
      dirichletPairing (spatialTorus3D L) E
        (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 p)
        (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 q) = 0)
    (hBd : ∀ p ∈ B, ∀ q ∈ B, plaqDist3D p q ≤ r₀ →
      |dirichletPairing (spatialTorus3D L) E
        (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 p)
        (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 q)| ≤ C_diag / β) :
    oneStepDirichletEnergy (spatialTorus3D L) E (blockAvgPlaqVec (spatialTorus3D L) E B) ≤
      (C_diag * ((2 * r₀ + 1 : ℕ) : ℝ) ^ 3) / (β * (B.card : ℝ)) := by
  have hcard : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hBne
  rw [oneStepDirichletEnergy_blockAvgPlaq_eq_doubleSum]
  have hrow : ∀ p ∈ B,
      ∑ q ∈ B, dirichletPairing (spatialTorus3D L) E
        (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 p)
        (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 q) ≤
      (C_diag / β) * ((2 * r₀ + 1 : ℕ) : ℝ) ^ 3 := by
    intro p hp
    have hfilt : ∑ q ∈ B, dirichletPairing (spatialTorus3D L) E
          (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 p)
          (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 q) =
        ∑ q ∈ B.filter (fun q => plaqDist3D p q ≤ r₀), dirichletPairing (spatialTorus3D L) E
          (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 p)
          (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 q) := by
      rw [← Finset.sum_filter_add_sum_filter_not B (fun q => plaqDist3D p q ≤ r₀)]
      have h0 : ∑ q ∈ B.filter (fun q => ¬ plaqDist3D p q ≤ r₀), dirichletPairing (spatialTorus3D L) E
          (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 p)
          (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 q) = 0 :=
        Finset.sum_eq_zero fun q hq => by
          have hmem := Finset.mem_filter.mp hq
          exact hZero p hp q hmem.1 (lt_of_not_ge hmem.2)
      rw [h0, add_zero]
    have hball_card : (B.filter (fun q => plaqDist3D p q ≤ r₀)).card ≤ (2 * r₀ + 1) ^ 3 := by
      have hsub : B.filter (fun q => plaqDist3D p q ≤ r₀) ⊆
          (Finset.univ.filter (fun y : Fin L × Fin L × Fin L => torusDist3D p.1 y ≤ r₀)).image
            (fun y => (y, d)) := by
        intro q hq
        have hmem := Finset.mem_filter.mp hq
        refine Finset.mem_image.mpr ⟨q.1, ?_, Prod.ext rfl (hB q hmem.1).symm⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.2⟩
      exact (Finset.card_le_card hsub).trans
        (Finset.card_image_le.trans (card_torusDist3D_le p.1 r₀))
    rw [hfilt]
    calc ∑ q ∈ B.filter (fun q => plaqDist3D p q ≤ r₀), dirichletPairing (spatialTorus3D L) E
          (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 p)
          (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 q)
        ≤ ∑ _q ∈ B.filter (fun q => plaqDist3D p q ≤ r₀), (C_diag / β) :=
          Finset.sum_le_sum fun q hq => by
            have hmem := Finset.mem_filter.mp hq
            exact (le_abs_self _).trans (hBd p hp q hmem.1 hmem.2)
      _ = ((B.filter (fun q => plaqDist3D p q ≤ r₀)).card : ℝ) * (C_diag / β) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((2 * r₀ + 1) ^ 3 : ℕ) : ℝ) * (C_diag / β) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hball_card) (div_nonneg hC hβ.le)
      _ = (C_diag / β) * ((2 * r₀ + 1 : ℕ) : ℝ) ^ 3 := by push_cast; ring
  calc ((B.card : ℝ) ^ 2)⁻¹ * ∑ p ∈ B, ∑ q ∈ B,
        dirichletPairing (spatialTorus3D L) E
          (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 p)
          (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 q)
      ≤ ((B.card : ℝ) ^ 2)⁻¹ * ∑ _p ∈ B, ((C_diag / β) * ((2 * r₀ + 1 : ℕ) : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hrow) (inv_nonneg.mpr (sq_nonneg _))
    _ = ((B.card : ℝ) ^ 2)⁻¹ * ((B.card : ℝ) * ((C_diag / β) * ((2 * r₀ + 1 : ℕ) : ℝ) ^ 3)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (C_diag * ((2 * r₀ + 1 : ℕ) : ℝ) ^ 3) / (β * (B.card : ℝ)) := by
        field_simp [hβ.ne', hcard.ne']

/-- **End-to-end continuum survival bridge from spatial exponential clustering + susceptibility:**
wires `oneStepDirichletEnergy_blockAvgPlaq_le_of_expClustering` directly into Wave 3's
`wilson_blockAvgPlaq_susceptibility_to_continuum_decay`. -/
theorem wilson_blockAvgPlaq_expClustering_to_continuum_decay
    (L : ℕ → ℕ) [∀ k, NeZero (L k)] {β a : ℕ → ℝ} (hβ : ∀ k, 0 < β k)
    (E : ∀ k, PrincipalEigenpair (spatialTorus3D (L k)) (β k))
    (d : ℕ → Fin 3) (B : ∀ k, Finset (spatialTorus3D (L k)).Plaq)
    (hBne : ∀ k, 0 < (B k).card) (hB : ∀ k, ∀ q ∈ B k, q.2 = d k)
    (hChi : ∀ k, 0 < blockPlaqSusceptibility (spatialTorus3D (L k)) (E k) (B k))
    (D : ∀ k, Set (physSubspace (spatialTorus3D (L k)))) (lag : ℕ → ℕ)
    {σ b K μ C_diag mass : ℝ} (hσ : 0 < σ) (hb : 0 < b) (hK : 0 ≤ K)
    (hμ : 0 < μ) (hC : 0 ≤ C_diag) (hMass : 0 < mass)
    (ha : ∀ k, 0 < a k) (ha_zero : Tendsto a atTop (nhds 0))
    (hLag : ∀ k, 1 ≤ lag k)
    (hJoint : ∃ᶠ k : ℕ in atTop,
      (∀ p ∈ B k, ∀ q ∈ B k,
        |dirichletPairing (spatialTorus3D (L k)) (E k)
          (smearedSinglePlaqVec (spatialTorus3D (L k)) (E k) 0 0 p)
          (smearedSinglePlaqVec (spatialTorus3D (L k)) (E k) 0 0 q)| ≤
        (C_diag / β k) * Real.exp (-μ * (plaqDist3D p q : ℝ))) ∧
      ((C_diag * torusSumConst3D μ) /
        (β k * blockPlaqSusceptibility (spatialTorus3D (L k)) (E k) (B k)) ≤ K * a k) ∧
      (∀ x ∈ D k, ⟪psi0Phys (spatialTorus3D (L k)) (E k), x⟫ = 0) ∧
      (∀ x, ⟪psi0Phys (spatialTorus3D (L k)) (E k), x⟫ = 0 → x ∈ closure (D k)) ∧
      (∀ x ∈ D k, ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
        corr (spatialTorus3D (L k)) (E k) x (lag k + n) ≤ C * (Real.exp (-mass * a k)) ^ n)) :
    let S := fun k => spatialTorus3D (L k)
    let v := fun k => blockAvgPlaqVec (S k) (E k) (B k)
    let T := fun k => groundNormalizedWilsonTransfer (S k) (E k)
    let ψ := fun k => normalizedWilsonPreparedState (S k) (E k) (v k) (a k) σ +
      psi0Phys (S k) (E k)
    let S_lat : ℕ → ℕ → ℝ := fun k n => ⟪ψ k, ((T k) ^ n) (ψ k)⟫
    ∃ (φ : ℕ → ℕ) (S_cont : ℝ → ℝ)
      (hRP : ∀ (N : ℕ) (τ : Fin N → ℝ), (∀ i, 0 ≤ τ i) → ∀ f : Fin N → ℝ,
        0 ≤ ∑ i : Fin N, ∑ j : Fin N, f i * f j * S_cont (τ i + τ j)),
      StrictMono φ ∧
      (∀ k, let j := φ k
            let n := Nat.floor (σ / a j) + 1
            Real.exp (-2 * (2 * K) * (σ + b)) * corr (S j) (E j) (v j) 0 ≤
              corr (S j) (E j) (v j) (n + n)) ∧
      (∀ t : ℝ, 0 ≤ t →
        Tendsto (fun k => ContinuumSchwingerLimitAndMassGap.S_phys a S_lat (φ k) t)
          atTop (nhds (S_cont t))) ∧
      (∀ t : ℝ, 0 ≤ t → |S_cont t - 1| ≤ 4 * Real.exp (-mass * t)) ∧
      (∃ ψ_exc : ContinuumSchwingerLimitAndMassGap.ContinuumOSHilbert S_cont hRP,
        (1 / 4 : ℝ) ≤ ‖ψ_exc‖ ^ 2) ∧
      (∀ Ω_cont : ContinuumSchwingerLimitAndMassGap.ContinuumOSHilbert S_cont hRP,
        ∃ φ_cont : ContinuumSchwingerLimitAndMassGap.ContinuumOSHilbert S_cont hRP,
          φ_cont ∉ Submodule.span ℝ {Ω_cont}) := by
  refine wilson_blockAvgPlaq_susceptibility_to_continuum_decay
    (fun k => spatialTorus3D (L k)) hβ E B hBne hChi D lag
    (C_cov := C_diag * torusSumConst3D μ) hσ hb hK hMass ha ha_zero hLag ?_
  refine hJoint.mono fun k hk => ?_
  rcases hk with ⟨hClust, hSus, hD1, hD2, hD3⟩
  exact ⟨oneStepDirichletEnergy_blockAvgPlaq_le_of_expClustering
      (hβ k) hμ hC (E k) (B k) (hBne k) (hB k) hClust, hSus, hD1, hD2, hD3⟩

#print axioms dirichletPairing_self
#print axioms blockAvgPlaqVec_eq_avg_sum
#print axioms oneStepDirichletEnergy_blockAvgPlaq_eq_doubleSum
#print axioms oneStepDirichletEnergy_blockAvgPlaq_eq_diag_add_offDiag
#print axioms sum_exp_neg_mul_torusDist1D_le
#print axioms sum_exp_neg_mul_torusDist3D_le
#print axioms card_torusDist3D_le
#print axioms oneStepDirichletEnergy_blockAvgPlaq_le_of_expClustering
#print axioms exists_cubeBlock_dirichlet_le_of_offDiagExpClustering
#print axioms oneStepDirichletEnergy_blockAvgPlaq_le_of_finiteRange
#print axioms wilson_blockAvgPlaq_expClustering_to_continuum_decay

end MathIR.YM.SU2WilsonTwoSliceClusteringDirichlet
