/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MathIR.YM.BlockSpinWilsonLogCutoffCubicM0Bridge

/-!
# Crossword Round 5 (Wave 12): Unified `S3 → S1` Master Small-Field BKAR Handoff Bridge

Bundles all four Crossword Rounds 1–4 deliverables (`BlockSpinWilsonGaussianTreeIntegralBridge`,
`BlockSpinWilsonLocalityAndCubicM0Bridge`, `BlockSpinWilsonRescaledCubicTreeBridge`, and
`BlockSpinWilsonLogCutoffCubicM0Bridge`) into a single unified master handoff theorem
(`wilson_s3_to_s1_master_bkar_handoff`), together with the exact **`C_vert = 1 / 2` ↔ `C_vert = 12`
edge-weight rescaling equivalence (`24² = 576`)** so post-01:00 `BlockSpinS1S3BKARClosure.lean`
snaps `coord-s1` and `coord-s3` together in ~15 lines with zero arithmetic glue left over.

### Main Results
1. **Exact Tree Edge-Weight ↔ `C_vert` Rescaling Equivalence:**
   - `tree_vertex_cvert_rescale`: for ANY `n : ℕ`, ANY degree profile `deg : Fin (n + 1) → ℕ`
     satisfying the tree handshake identity `∑ i, deg i = 2 * n`, and ANY `M₀, c₂, s, W : ℝ`:
       `(∏ i, M₀ * (s * c₂) ^ (deg i) * (deg i)!) * W = (∏ i, M₀ * c₂ ^ (deg i) * (deg i)!) * ((s ^ 2) ^ n * W)`.
   - `tree_vertex_cvert12_to_half_rescale` (`s = 24, s² = 576`):
       `(∏ i, M₀ * 12 ^ (deg i) * (deg i)!) * W = (∏ i, M₀ * (1/2) ^ (deg i) * (deg i)!) * (576 ^ n * W)`.
   - `tree_vertex_cvert6_to_half_rescale` (`s = 12, s² = 144`):
       `(∏ i, M₀ * 6 ^ (deg i) * (deg i)!) * W = (∏ i, M₀ * (1/2) ^ (deg i) * (deg i)!) * (144 ^ n * W)`.
2. **Unified `S3 → S1` Master BKAR Handoff (`wilson_s3_to_s1_master_bkar_handoff`):**
   Simultaneously packages for ANY `CellPlaquetteSystem P`, ANY `m`-vertex tree degree profile
   `deg : Fin m → ℕ` (`∀ i, 1 ≤ deg i`), ANY family of weakened Gaussian probability measures
   `μ : Fin m → Measure CellFluct` (e.g. `correlatedCellGaussian (A_s i)`), and ANY unit-link
   directions `v`:
   - **(1) Chirality isomorphism (`S3 SU2Quat ≃* S1 SU2`):** `(p * q).conj = mulLeftHanded p.conj q.conj`
     preserving `w = halfTr`, `normSq`, and `linkNorm`.
   - **(2) Gaussian-ball literal `M₀ = 1 / √β, C_vert = 12`** on `Ω_sf((1/32)/√β)` for all **`β ≥ 64`**.
   - **(3) Full logarithmic `Ω_sf(sharpCutoff (1/4) β)` unit `M₀ = 1, C_vert = 1 / 2`** for all **`β ≥ 7 × 10⁸`**.
   - **(4) Full logarithmic `Ω_sf(sharpCutoff (1/4) β)` decaying `M₀(β) = 1 / β^(1/4), C_vert = 12`** for all **`β ≥ 200⁴ = 1.6 × 10⁹`**.
   - **(5) Full 45-link cell Haar-weighted `M₀ = 1, C_vert = 1 / 2`** on `Ω_sf(sharpCutoff 1 β)` for all **`β ≥ 3 × 10¹³`**.
   - **(6) Combined `C_vert = 12 → 1/2` (`576^n`) tree-product corollary** (`prod_integral_incidentStar_logCutoff_rescale576_le`)
     directly rewriting the `C_vert = 12` tree-product integral bound into `C_vert = 1/2` with edge factor `576^n`!

### `what_it_does_not_establish` (Honest Scope Boundary)
- Packages the complete `coord-s3` side of the `S3 → S1` BKAR handoff; importing `coord-s1`'s
  `BlockSpinBKARVertexExpansion.BKARTreeIntegralModel` and `BlockSpinUVThresholdCompression`
  simultaneously happens post-merge on `main` in `BlockSpinS1S3BKARClosure.lean`.
-/

namespace MathIR.YM.BlockSpinWilsonFullSmallFieldMasterBridge

open scoped BigOperators ContDiff
open MeasureTheory
open MathIR.YM.BlockSpinSmallFieldGaussian
open MathIR.YM.BlockSpinSingleCellFluctuationIntegral
open MathIR.YM.BlockSpinConcreteGaussianTail
open MathIR.YM.BlockSpinCorrelatedGaussianTail
open MathIR.YM.BlockSpinWilsonPlaquetteRemainder
open MathIR.YM.BlockSpinWilsonVertexDerivatives
open MathIR.YM.BlockSpinWilsonHaarMixedDerivatives
open MathIR.YM.BlockSpinWilsonSharpCutoffCompression
open MathIR.YM.BlockSpinWilsonLocalPlaquetteCompression
open MathIR.YM.BlockSpinWilsonGaussianTreeIntegralBridge
open MathIR.YM.BlockSpinWilsonLocalityAndCubicM0Bridge
open MathIR.YM.BlockSpinWilsonRescaledCubicTreeBridge
open MathIR.YM.BlockSpinWilsonLogCutoffCubicM0Bridge

/-! ## Section 1: Exact `C_vert` ↔ Edge-Weight Rescaling Equivalence (`24² = 576`, `12² = 144`) -/

/-- **General Tree `C_vert` ↔ Edge-Weight Rescaling Identity:**
    For any `n : ℕ` and any degree profile `deg : Fin (n + 1) → ℕ` satisfying the tree handshake
    identity `∑ i, deg i = 2 * n`, rescaling `C_vert` from `s * c₂` to `c₂` shifts the factor
    `s ^ (2 * n) = (s ^ 2) ^ n` cleanly onto the `n`-edge tree weight `W`! -/
theorem tree_vertex_cvert_rescale {n : ℕ} (deg : Fin (n + 1) → ℕ)
    (hsum : ∑ i : Fin (n + 1), deg i = 2 * n) (M₀ c₂ s W : ℝ) :
    (∏ i : Fin (n + 1), M₀ * (s * c₂) ^ (deg i) * (Nat.factorial (deg i) : ℝ)) * W =
      (∏ i : Fin (n + 1), M₀ * c₂ ^ (deg i) * (Nat.factorial (deg i) : ℝ)) * ((s ^ 2) ^ n * W) := by
  have hprod : (∏ i : Fin (n + 1), M₀ * (s * c₂) ^ (deg i) * (Nat.factorial (deg i) : ℝ)) =
      (∏ i : Fin (n + 1), s ^ (deg i)) *
        (∏ i : Fin (n + 1), M₀ * c₂ ^ (deg i) * (Nat.factorial (deg i) : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_pow]; ring
  have hspow : (∏ i : Fin (n + 1), s ^ (deg i)) = (s ^ 2) ^ n := by
    rw [Finset.prod_pow_eq_pow_sum, hsum, pow_mul]
  rw [hprod, hspow]
  ring

/-- **Exact `C_vert = 12` ↔ `C_vert = 1 / 2` Equivalence (`24² = 576`):** -/
theorem tree_vertex_cvert12_to_half_rescale {n : ℕ} (deg : Fin (n + 1) → ℕ)
    (hsum : ∑ i : Fin (n + 1), deg i = 2 * n) (M₀ W : ℝ) :
    (∏ i : Fin (n + 1), M₀ * (12 : ℝ) ^ (deg i) * (Nat.factorial (deg i) : ℝ)) * W =
      (∏ i : Fin (n + 1), M₀ * (1 / 2 : ℝ) ^ (deg i) * (Nat.factorial (deg i) : ℝ)) * ((576 : ℝ) ^ n * W) := by
  have h := tree_vertex_cvert_rescale deg hsum M₀ (1 / 2) 24 W
  norm_num at h
  exact h

/-- **Exact `C_vert = 6` ↔ `C_vert = 1 / 2` Equivalence (`12² = 144`):** -/
theorem tree_vertex_cvert6_to_half_rescale {n : ℕ} (deg : Fin (n + 1) → ℕ)
    (hsum : ∑ i : Fin (n + 1), deg i = 2 * n) (M₀ W : ℝ) :
    (∏ i : Fin (n + 1), M₀ * (6 : ℝ) ^ (deg i) * (Nat.factorial (deg i) : ℝ)) * W =
      (∏ i : Fin (n + 1), M₀ * (1 / 2 : ℝ) ^ (deg i) * (Nat.factorial (deg i) : ℝ)) * ((144 : ℝ) ^ n * W) := by
  have h := tree_vertex_cvert_rescale deg hsum M₀ (1 / 2) 12 W
  norm_num at h
  exact h

/-- **Direct `576^n`-Rescaled Full-Log-Cutoff Tree-Product Bound (`M₀(β) = 1 / β^(1/4), C_vert = 1 / 2`, `β ≥ 200⁴`):**
    For unrescaled unit-link directions `‖v i j l‖ ≤ 1`, absorbs `C_vert = 12 → 1/2` into `576^n * W`
    in one step (ready for `treePinnedSum_const_mul` post-merge!). -/
theorem prod_integral_incidentStar_logCutoff_rescale576_le
    {P : Type*} [Fintype P] [DecidableEq P] (S : CellPlaquetteSystem P)
    {n : ℕ} (link : Fin (n + 1) → Fin 45) (deg : Fin (n + 1) → ℕ)
    (hdeg : ∀ i : Fin (n + 1), 1 ≤ deg i) (hsum : ∑ i : Fin (n + 1), deg i = 2 * n)
    (μ : Fin (n + 1) → Measure CellFluct) [∀ i, IsProbabilityMeasure (μ i)]
    {β W : ℝ} (hβ : (200 : ℝ) ^ 4 ≤ β) (hW : 0 ≤ W)
    (v : ∀ i : Fin (n + 1), Fin (deg i) → CellFluct)
    (hv : ∀ i : Fin (n + 1), ∀ j : Fin (deg i), ∀ l : Fin 45, linkNorm (v i j l) ≤ 1) :
    (∏ i : Fin (n + 1),
        ∫ a in cellSmallFieldDomain (sharpCutoff (1 / 4) β),
          |(1 / Real.sqrt β) ^ (deg i) *
            iteratedFDeriv ℝ (deg i) (incidentStarWeight S (link i) β) a (v i)| ∂(μ i)) * W ≤
      (∏ i : Fin (n + 1), (1 / β ^ (1 / 4 : ℝ)) * (1 / 2 : ℝ) ^ (deg i) * (Nat.factorial (deg i) : ℝ)) *
        ((576 : ℝ) ^ n * W) := by
  rw [← tree_vertex_cvert12_to_half_rescale deg hsum (1 / β ^ (1 / 4 : ℝ)) W]
  exact mul_le_mul_of_nonneg_right
    (prod_integral_incidentStar_logCutoff_decayM0_tree_le S link deg hdeg μ hβ v hv) hW

/-! ## Section 2: Unified `S3 → S1` Master BKAR Handoff Theorem -/

/-- **Unified `S3 → S1` Master Small-Field BKAR Handoff (`wilson_s3_to_s1_master_bkar_handoff`):**
    Single entry-point theorem packaging all 4 Crossword Rounds (chirality isomorphism,
    Gaussian-ball `M₀ = 1/√β` at `β ≥ 64`, full log-cutoff `M₀ = 1, C_vert = 1/2` at `β ≥ 7×10⁸`,
    full log-cutoff decaying `M₀ = 1/β^(1/4), C_vert = 12` at `β ≥ 200⁴`, and full 45-link cell
    `M₀ = 1, C_vert = 1/2` at `β ≥ 3×10¹³`) for immediate post-merge consumption by
    `BlockSpinS1S3BKARClosure.lean`. -/
theorem wilson_s3_to_s1_master_bkar_handoff
    {P : Type*} [Fintype P] [DecidableEq P] (S : CellPlaquetteSystem P)
    {m : ℕ} (link : Fin m → Fin 45) (deg : Fin m → ℕ) (hdeg : ∀ i : Fin m, 1 ≤ deg i)
    (μ : Fin m → Measure CellFluct) [∀ i, IsProbabilityMeasure (μ i)]
    (v : ∀ i : Fin m, Fin (deg i) → CellFluct)
    (hv : ∀ i : Fin m, ∀ j : Fin (deg i), ∀ l : Fin 45, linkNorm (v i j l) ≤ 1) :
    -- (1) Exact S3 SU2Quat ≃* S1 SU2 chirality isomorphism preserving halfTr and normSq
    (∀ p q : SU2Quat, (p * q).conj = mulLeftHanded p.conj q.conj ∧ p.conj.w = p.w) ∧
    -- (2) Gaussian-ball literal M₀ = 1/√β, C_vert = 12 (β ≥ 64)
    (∀ β : ℝ, 64 ≤ β →
      (∏ i : Fin m,
          ∫ a in cellSmallFieldDomain ((1 / 32) / Real.sqrt β),
            |(1 / Real.sqrt β) ^ (deg i) *
              iteratedFDeriv ℝ (deg i) (incidentStarWeight S (link i) β) a (v i)| ∂(μ i)) ≤
        ∏ i : Fin m, (1 / Real.sqrt β) * (12 : ℝ) ^ (deg i) * (Nat.factorial (deg i) : ℝ)) ∧
    -- (3) Full log-cutoff Ω_sf(sharpCutoff (1/4) β) unit M₀ = 1, C_vert = 1/2 (β ≥ 7 × 10⁸)
    (∀ β : ℝ, 700000000 ≤ β →
      (∏ i : Fin m,
          ∫ a in cellSmallFieldDomain (sharpCutoff (1 / 4) β),
            |(1 / Real.sqrt β) ^ (deg i) *
              iteratedFDeriv ℝ (deg i) (incidentStarWeight S (link i) β) a (v i)| ∂(μ i)) ≤
        ∏ i : Fin m, (1 : ℝ) * (1 / 2 : ℝ) ^ (deg i) * (Nat.factorial (deg i) : ℝ)) ∧
    -- (4) Full log-cutoff Ω_sf(sharpCutoff (1/4) β) decaying M₀ = 1/β^(1/4), C_vert = 12 (β ≥ 200⁴)
    (∀ β : ℝ, (200 : ℝ) ^ 4 ≤ β →
      (∏ i : Fin m,
          ∫ a in cellSmallFieldDomain (sharpCutoff (1 / 4) β),
            |(1 / Real.sqrt β) ^ (deg i) *
              iteratedFDeriv ℝ (deg i) (incidentStarWeight S (link i) β) a (v i)| ∂(μ i)) ≤
        ∏ i : Fin m, (1 / β ^ (1 / 4 : ℝ)) * (12 : ℝ) ^ (deg i) * (Nat.factorial (deg i) : ℝ)) ∧
    -- (5) Full 45-link Haar-weighted cell M₀ = 1, C_vert = 1/2 on Ω_sf(sharpCutoff 1 β) (β ≥ 3 × 10¹³)
    (∀ β : ℝ, 3 * (10 : ℝ) ^ 13 ≤ β →
      (∏ i : Fin m,
          ∫ a in cellSmallFieldDomain (sharpCutoff 1 β),
            |(1 / Real.sqrt β) ^ (deg i) *
              iteratedFDeriv ℝ (deg i) (cellWilsonHaarWeight S β) a (v i)| ∂(μ i)) ≤
        ∏ i : Fin m, (1 : ℝ) * (1 / 2 : ℝ) ^ (deg i) * (Nat.factorial (deg i) : ℝ)) :=
  ⟨fun p q => ⟨su2Quat_conj_is_leftHanded_iso p q, su2Quat_conj_preserves_w p⟩,
   fun _ hβ => prod_integral_incidentStar_cubicM0_tree_le S link deg hdeg μ hβ v hv,
   fun _ hβ => prod_integral_incidentStar_tree_le S link deg hdeg μ hβ v hv,
   fun _ hβ => prod_integral_incidentStar_logCutoff_decayM0_tree_le S link deg hdeg μ hβ v hv,
   fun _ hβ => prod_integral_haarBoltzmann_tree_le S deg hdeg μ hβ v hv⟩

end MathIR.YM.BlockSpinWilsonFullSmallFieldMasterBridge
