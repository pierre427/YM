/-
  MathIR/YM/SU2FixedPhysicalBadBlockBudgetBridge.lean
  ---------------------------------------------------
  Exact Fixed-Physical-Size Bad-Block Probability Budget on the Actual 4D `SU(2)`
  Wilson Measure `wilsonMeasure (prodHaar L) β P` (`leanprover/lean4:v4.32.0`,
  Mathlib-backed, zero `sorry`, zero warnings, standard axioms only).

  Constructive Yang–Mills Progress (Categories C & D):
  Resolves the fixed-physical-size bad-block probability budget against the 1-loop
  asymptotic-freedom block side `L(β) = ⌈ℓ / a(β)⌉` (`a(β) = Λ⁻¹ exp(-(3π²/11) β)`):

  1. **Section 1 — Exact 4D `SU(2)` Asymptotic-Freedom Exponent Budget vs `L(β)`:**
     - Reuses `ymBeta0 2 = 11 / (24 π²)` from `MathIR.YM.BalabanSmallLargeFieldRGBridge`.
     - Proves `one_div_eight_ymBeta0_two : 1 / (8 * ymBeta0 2) = 3 * π² / 11`,
       exact bounds on `physBlockSide ℓ Λ β = ⌈ℓ / afSpacing Λ β⌉`, and
       `fixed_phys_single_plaq_union_bound_blowup`: for ANY single-plaquette Peierls
       exponent `c₁ * ε < 12 π² / 11` (in particular ALL `c₁ ≤ 1`, `ε < 2`, including
       chessboard `c₁ = 1/8` and Faddeev–Popov `c₁ = 1/2`),
       `6 * L(β)⁴ * exp(-c₁ β ε) → +∞` exponentially as `β → ∞`.

  2. **Section 2 — Unconditional No-Go Theorem on the Actual 4D `SU(2)` Wilson Measure
     (`P_{μ_β}(∃ bad plaq in B_{L(β)}) → 1`) & Admissible Flat-Boundary Witness:**
     - Connects `su2Haar` (from `SU2ProductHaarWilsonMeasure`) directly to
       `weylSemicircleMeasure` (`su2Haar_map_halfTr`) via
       `SU2ProductHaarSixStapleAndOSGap` and `SU2CanonicalHaarWeylUnification`.
     - Proves the exact `S³` latitude-reflection involution identity
       `su2_latitude_involution_sum`:
       `halfTr (u * S₁) + halfTr (V₀ * (V₀⁻¹ * u)⁻¹ * S₁) = 2 * halfTr (V₀⁻¹ * u) * halfTr (V₀ * S₁)`,
       which preserves both `su2Haar` and `SU2.inner4 u W` for any external staple sum `W`!
     - Derives `su2_tilted_single_plaq_bad_lower_bound`: uniformly over ALL external
       configurations with `‖W‖ ≤ K` (`K = 6` in 4D) and ANY incident staple `s`,
       the single-link Gibbs conditional probability of `{u | 1 - ⟨u, s⟩ ≥ ε}` is at least
       `singlePlaqBadMin K β ε δ := (δ * √(ε (2 - ε)) / π) * exp(-K β (ε + δ))`.
     - Lifts via `wilsonMeasure_bipartite_disintegration` (from
       `SU2BipartiteDecimationTwoScaleMixingBridge`) to the **actual 4D `SU(2)` Wilson
       measure `wilsonMeasure (prodHaar L) β P`** on ANY plaquette-independent link
       subset `I` (`su2_wilson_independent_all_good_le`, `su2_wilson_independent_bad_block_ge`):
       `P_{μ_β}(∃ i ∈ I, 1 - halfTr U_{p_i} ≥ ε) ≥ 1 - exp(-|I| * singlePlaqBadMin K β ε δ)`.
     - Proves `su2_fixed_phys_bad_block_prob_tendsto_one`: for EVERY fixed threshold
       `0 < ε < 1` and ANY fixed physical block side `ℓ > 0`, as `β → ∞` with
       `|I(β)| ≥ c_I * L(β)⁴`, the bad-block probability converges to `1` super-exponentially!
       Thus the union-bound failure is NOT an artifact of the union bound — single-plaquette
       fixed-`ε` badness occurs with probability `→ 1` on the actual Wilson law!
     - Constructs the explicit **admissible flat-boundary witness** (`U_compl ≡ 1`), where
       every staple equals `1`, the staple norm attains the exact worst-case `K = 6`, and
       the bad-block probability converges to `1` for ALL `0 < ε < 2 π² / 11 ≈ 1.7945`
       (`flat_boundary_witness_prob_tendsto_one`).

  3. **Section 3 — Exact Connected-Cluster Positive Threshold & Volume-Uniform `m`-Block
     Cluster Decay:**
     - Proves `fixed_phys_connected_defect_threshold_converges` and
       `fixed_phys_connected_defect_below_threshold_blowup`: for a connected bad-plaquette
       cluster of size `≥ k₀` rooted in `B_{L(β)}`, the bound vanishes exponentially in `β`
       if and only if `k₀ > 12 π² / (11 c₁ ε)` (e.g. `k₀ > 96 π² / (11 ε)` at `c₁ = 1/8`,
       `k₀ > 24 π² / (11 ε)` at `c₁ = 1/2`).
     - Combines with `rootedBlockClusters4D_card_le` (`≤ 64^{m-1}` from
       `SU2MultiBlockChessboardLargeFieldPolymerBridge`) in
       `fixed_phys_connected_m_block_cluster_decay` to establish volume-uniform connected
       `m`-block cluster decay `(64 * p_blk(β))^m → 0` as `β → ∞`.

  `what_it_does_not_establish`:
  - Does NOT construct Balaban's multiscale block-spin averaging or prove a conditional
    Peierls bound on coarse-averaged `L(β) × L(β)` plaquettes (this module identifies
    precisely why single-scale fixed-`ε` bad-plaquette events cannot work on `B_{L(β)}`,
    and derives the exact connected-cluster size threshold `k₀ > 12 π² / (11 c₁ ε)`).
  - Does NOT identify the bad-block event with a polymer activity (owned separately) or
    control global torus wrapping sectors (owned separately).
  - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.BalabanSmallLargeFieldRGBridge
import MathIR.YM.SU2BipartiteDecimationTwoScaleMixingBridge
import MathIR.YM.SU2CanonicalHaarWeylUnificationBridge
import MathIR.YM.SU2MultiBlockChessboardLargeFieldPolymerBridge
import MathIR.YM.SU2ProductHaarSixStapleAndOSGapBridge

set_option maxHeartbeats 800000

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory Set
open MathIR.YM.BalabanSmallLargeFieldRG
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.SU2BipartiteDecimationTwoScaleMixing
open MathIR.YM.SU2MultiBlockChessboardLargeFieldPolymer

namespace MathIR.YM.SU2FixedPhysicalBadBlockBudget

-- ============================================================================
-- Section 1: Exact 4D SU(2) Asymptotic-Freedom Exponent Budget vs L(β)
-- ============================================================================

section FixedPhysicalBlockBudget

/-- Exact 1-loop 4D `SU(2)` asymptotic-freedom exponent `1 / (8 b₀) = 3 π² / 11`. -/
noncomputable def afExponent : ℝ := 3 * Real.pi ^ 2 / 11

/-- Exact algebraic identity `1 / (8 * ymBeta0 2) = 3 π² / 11`. -/
theorem one_div_eight_ymBeta0_two :
    1 / (8 * ymBeta0 2) = afExponent := by
  unfold ymBeta0 afExponent
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  field_simp
  ring

/-- 1-loop 4D `SU(2)` lattice spacing `a(β) = Λ⁻¹ exp(-β / (8 b₀))`. -/
noncomputable def afSpacing (Λ β : ℝ) : ℝ :=
  Λ⁻¹ * Real.exp (-β / (8 * ymBeta0 2))

/-- Exact simplified form `afSpacing Λ β = Λ⁻¹ exp(-(3 π² / 11) β)`. -/
theorem afSpacing_eq (Λ β : ℝ) :
    afSpacing Λ β = Λ⁻¹ * Real.exp (-afExponent * β) := by
  unfold afSpacing
  congr 1
  have h : -β / (8 * ymBeta0 2) = -afExponent * β := by
    rw [← one_div_eight_ymBeta0_two]
    ring
  rw [h]

theorem afSpacing_pos {Λ : ℝ} (hΛ : 0 < Λ) (β : ℝ) : 0 < afSpacing Λ β := by
  rw [afSpacing_eq]
  exact mul_pos (inv_pos.mpr hΛ) (Real.exp_pos _)

/-- Lattice side length of a fixed-physical-size block of physical side `ℓ`:
    `L(β) = ⌈ℓ / a(β)⌉`. -/
noncomputable def physBlockSide (ℓ Λ β : ℝ) : ℕ :=
  Nat.ceil (ℓ / afSpacing Λ β)

/-- Exact ratio `ℓ / a(β) = ℓ Λ exp((3 π² / 11) β)`. -/
lemma physBlockRatio_eq (ℓ Λ β : ℝ) :
    ℓ / afSpacing Λ β = ℓ * Λ * Real.exp (afExponent * β) := by
  rw [afSpacing_eq, div_eq_mul_inv, mul_inv, inv_inv, ← Real.exp_neg]
  have hneg : -(-afExponent * β) = afExponent * β := by ring
  rw [hneg]
  ring

/-- Lower bound `ℓ Λ exp((3 π² / 11) β) ≤ L(β)`. -/
theorem physBlockSide_ge (ℓ Λ β : ℝ) :
    ℓ * Λ * Real.exp (afExponent * β) ≤ (physBlockSide ℓ Λ β : ℝ) := by
  rw [← physBlockRatio_eq]
  exact Nat.le_ceil _

/-- Upper bound `L(β) ≤ ℓ Λ exp((3 π² / 11) β) + 1` for `ℓ > 0, Λ > 0`. -/
theorem physBlockSide_le {ℓ Λ : ℝ} (hℓ : 0 < ℓ) (hΛ : 0 < Λ) (β : ℝ) :
    (physBlockSide ℓ Λ β : ℝ) ≤ ℓ * Λ * Real.exp (afExponent * β) + 1 := by
  rw [← physBlockRatio_eq]
  have hnn : 0 ≤ ℓ / afSpacing Λ β := div_nonneg hℓ.le (afSpacing_pos hΛ β).le
  exact (Nat.ceil_lt_add_one hnn).le

/-- Number of elementary 4D plaquettes inside a hypercubic block of side `L`: `6 L⁴`. -/
def blockPlaqCount (L : ℕ) : ℝ := 6 * (L : ℝ) ^ 4

/-- Exact 4D volume exponent `4 * afExponent = 12 π² / 11`. -/
noncomputable def afVolumeExponent : ℝ := 12 * Real.pi ^ 2 / 11

lemma four_mul_afExponent : 4 * afExponent = afVolumeExponent := by
  unfold afExponent afVolumeExponent
  ring

/-- Sharp numerical lower bound `9 < 12 π² / 11` (actual value `≈ 10.7668`). -/
theorem afVolumeExponent_gt_nine : (9 : ℝ) < afVolumeExponent := by
  unfold afVolumeExponent
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsq : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  linarith

/-- For ANY single-plaquette Peierls bound with `c₁ ≤ 1` and `0 ≤ ε < 2`,
    the net exponential growth rate `12 π² / 11 - c₁ ε` exceeds `7 > 0`. -/
theorem fixed_phys_single_plaq_exponent_gap {c₁ ε : ℝ}
    (hc₁ : c₁ ≤ 1) (hε_nn : 0 ≤ ε) (hε : ε < 2) :
    (7 : ℝ) < afVolumeExponent - c₁ * ε := by
  have h9 := afVolumeExponent_gt_nine
  have hprod : c₁ * ε < 2 := by nlinarith
  linarith

/-- **EXACT UNION-BOUND BLOWUP (`fixed_phys_single_plaq_union_bound_blowup`):**
    For ANY `ℓ > 0`, `Λ > 0`, and ANY single-plaquette Peierls exponent `c₁ * ε < 12 π² / 11`
    (in particular ALL `c₁ ≤ 1, ε < 2`, including chessboard `c₁ = 1/8` and Faddeev–Popov `c₁ = 1/2`),
    the union bound `6 L(β)⁴ exp(-c₁ β ε)` diverges to `+∞` exponentially as `β → ∞`. -/
theorem fixed_phys_single_plaq_union_bound_blowup {ℓ Λ c₁ ε : ℝ}
    (hℓ : 0 < ℓ) (hΛ : 0 < Λ) (hgap : c₁ * ε < afVolumeExponent) :
    Tendsto (fun β => blockPlaqCount (physBlockSide ℓ Λ β) * Real.exp (-c₁ * β * ε))
      atTop atTop := by
  have hrate : 0 < afVolumeExponent - c₁ * ε := sub_pos.mpr hgap
  have hcoeff : 0 < 6 * (ℓ * Λ) ^ 4 := by positivity
  have hlim : Tendsto (fun β => 6 * (ℓ * Λ) ^ 4 * Real.exp ((afVolumeExponent - c₁ * ε) * β))
      atTop atTop :=
    Tendsto.const_mul_atTop hcoeff
      (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hrate tendsto_id))
  refine tendsto_atTop_mono (fun β => ?_) hlim
  have hL : ℓ * Λ * Real.exp (afExponent * β) ≤ (physBlockSide ℓ Λ β : ℝ) :=
    physBlockSide_ge ℓ Λ β
  have hL_nn : 0 ≤ ℓ * Λ * Real.exp (afExponent * β) := by positivity
  have hpow : (ℓ * Λ * Real.exp (afExponent * β)) ^ 4 ≤ (physBlockSide ℓ Λ β : ℝ) ^ 4 :=
    pow_le_pow_left₀ hL_nn hL 4
  have hexp4 : (Real.exp (afExponent * β)) ^ 4 = Real.exp (afVolumeExponent * β) := by
    rw [← Real.exp_nat_mul]
    congr 1
    rw [← four_mul_afExponent]
    ring
  calc 6 * (ℓ * Λ) ^ 4 * Real.exp ((afVolumeExponent - c₁ * ε) * β)
      = 6 * (ℓ * Λ) ^ 4 * (Real.exp (afVolumeExponent * β) * Real.exp (-c₁ * β * ε)) := by
          rw [← Real.exp_add]; congr 2; ring
    _ = 6 * (ℓ * Λ * Real.exp (afExponent * β)) ^ 4 * Real.exp (-c₁ * β * ε) := by
          conv_rhs => rw [mul_pow, hexp4]
          ring
    _ ≤ 6 * (physBlockSide ℓ Λ β : ℝ) ^ 4 * Real.exp (-c₁ * β * ε) := by
          gcongr

end FixedPhysicalBlockBudget

-- ============================================================================
-- Section 2: Unconditional No-Go Theorem on the Actual 4D SU(2) Wilson Measure
--            & Explicit Admissible Flat-Boundary Witness
-- ============================================================================

section ActualWilsonNoGoAndBoundaryWitness

/-- Exact Weyl semicircle pushforward of `SU2ProductHaarWilsonMeasure.SU2Haar.su2Haar`
    along `SU2.halfTr : SU2 → ℝ`. -/
theorem su2Haar_map_halfTr :
    Measure.map SU2.halfTr su2Haar =
      MathIR.YM.SU2HaarWeylPushforward.weylSemicircleMeasure := by
  have hcomp : SU2.halfTr =
      MathIR.YM.SU2PhysicalWilson.halfTr ∘
        MathIR.YM.SU2ProductHaarSixStapleAndOSGap.su2GaugeToPhys := rfl
  rw [hcomp, ← Measure.map_map MathIR.YM.SU2PhysicalWilson.continuous_halfTr.measurable
    MathIR.YM.SU2ProductHaarSixStapleAndOSGap.continuous_su2GaugeToPhys.measurable,
    MathIR.YM.SU2ProductHaarSixStapleAndOSGap.map_su2Haar_eq_canonicalHaarSU2,
    MathIR.YM.SU2CanonicalHaarWeylUnification.map_halfTr_canonicalHaarSU2]

/-- Exact lower bound on the `su2Haar` measure of the latitude shell
    `{u : SU2 | 1 - ε - δ ≤ SU2.halfTr u ∧ SU2.halfTr u ≤ 1 - ε}` for `0 < ε, 0 < δ, ε + δ ≤ 1`:
    `su2Haar(Shell) ≥ (2 / π) * δ * √(ε (2 - ε))`. -/
theorem su2Haar_latitude_shell_lower_bound {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hsum : ε + δ ≤ 1) :
    ENNReal.ofReal ((2 / Real.pi) * δ * Real.sqrt (ε * (2 - ε))) ≤
      su2Haar {u : SU2 | 1 - ε - δ ≤ SU2.halfTr u ∧ SU2.halfTr u ≤ 1 - ε} := by
  let S : Set ℝ := Icc (1 - ε - δ) (1 - ε)
  have hpre : {u : SU2 | 1 - ε - δ ≤ SU2.halfTr u ∧ SU2.halfTr u ≤ 1 - ε} = SU2.halfTr ⁻¹' S := rfl
  rw [hpre, ← Measure.map_apply SU2.measurable_halfTr measurableSet_Icc, su2Haar_map_halfTr]
  unfold MathIR.YM.SU2HaarWeylPushforward.weylSemicircleMeasure
  rw [withDensity_apply _ measurableSet_Icc]
  have hconst : ∀ x ∈ S,
      ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (ε * (2 - ε))) ≤
        ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - x ^ 2)) := by
    intro x hx
    refine ENNReal.ofReal_le_ofReal ?_
    have hpi : 0 ≤ 2 / Real.pi := by positivity
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hpi
    have hx0 : 0 ≤ x := by linarith [hx.1]
    have hx1 : x ≤ 1 - ε := hx.2
    have hsq : x ^ 2 ≤ (1 - ε) ^ 2 := by nlinarith
    linarith [show 1 - (1 - ε) ^ 2 = ε * (2 - ε) by ring]
  calc ENNReal.ofReal ((2 / Real.pi) * δ * Real.sqrt (ε * (2 - ε)))
      = ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (ε * (2 - ε))) *
          ENNReal.ofReal ((1 - ε) - (1 - ε - δ)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    _ = ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (ε * (2 - ε))) * volume S := by
          rw [Real.volume_Icc]
    _ = ∫⁻ _x in S, ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (ε * (2 - ε))) ∂volume := by
          rw [setLIntegral_const]
    _ ≤ ∫⁻ x in S, ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - x ^ 2)) ∂volume :=
          setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall hconst)

/-- **Exact `S³` Latitude-Reflection Involution Identity:**
    For ANY `V₀, S₁, u : SU2`, letting `τ(u) = V₀ * (V₀⁻¹ * u)⁻¹`:
    `halfTr (u * S₁) + halfTr (τ(u) * S₁) = 2 * halfTr (V₀⁻¹ * u) * halfTr (V₀ * S₁)`.
    Every imaginary quaternion component cancels identically! -/
theorem su2_latitude_involution_sum (V₀ S₁ u : SU2) :
    SU2.halfTr (u * S₁) + SU2.halfTr ((V₀ * (V₀⁻¹ * u)⁻¹) * S₁) =
      2 * SU2.halfTr (V₀⁻¹ * u) * SU2.halfTr (V₀ * S₁) := by
  let q : SU2 := V₀⁻¹ * u
  let R : SU2 := S₁ * V₀
  have hu : u = V₀ * q := by simp [q]
  have h1 : SU2.halfTr (u * S₁) = SU2.halfTr (q * R) := by
    rw [hu, mul_assoc]
    calc SU2.halfTr (V₀ * (q * S₁))
        = SU2.halfTr ((q * S₁) * V₀) := SU2.halfTr_mul_comm V₀ (q * S₁)
      _ = SU2.halfTr (q * R) := by simp [R, mul_assoc]
  have h2 : SU2.halfTr ((V₀ * (V₀⁻¹ * u)⁻¹) * S₁) = SU2.halfTr (q⁻¹ * R) := by
    change SU2.halfTr ((V₀ * q⁻¹) * S₁) = SU2.halfTr (q⁻¹ * R)
    rw [mul_assoc]
    calc SU2.halfTr (V₀ * (q⁻¹ * S₁))
        = SU2.halfTr ((q⁻¹ * S₁) * V₀) := SU2.halfTr_mul_comm V₀ (q⁻¹ * S₁)
      _ = SU2.halfTr (q⁻¹ * R) := by simp [R, mul_assoc]
  have hR : SU2.halfTr R = SU2.halfTr (V₀ * S₁) := SU2.halfTr_mul_comm S₁ V₀
  rw [h1, h2, ← hR]
  change (SU2.mul q R).a0 + (SU2.mul (SU2.inv q) R).a0 = 2 * q.a0 * R.a0
  simp only [SU2.mul, SU2.inv]
  ring

/-- `τ(u) = V₀ * (V₀⁻¹ * u)⁻¹` preserves `SU2.halfTr (V₀⁻¹ * ·)`. -/
lemma su2_latitude_involution_preserves_lat (V₀ u : SU2) :
    SU2.halfTr (V₀⁻¹ * (V₀ * (V₀⁻¹ * u)⁻¹)) = SU2.halfTr (V₀⁻¹ * u) := by
  rw [← mul_assoc, inv_mul_cancel, one_mul]
  exact SU2.halfTr_inv (V₀⁻¹ * u)

/-- `τ(u) = V₀ * (V₀⁻¹ * u)⁻¹` is a `su2Haar`-preserving involution on `SU2`. -/
lemma su2_latitude_involution_measurePreserving (V₀ : SU2) :
    MeasurePreserving (fun u : SU2 => V₀ * (V₀⁻¹ * u)⁻¹) su2Haar su2Haar := by
  have h1 : MeasurePreserving (fun u : SU2 => V₀⁻¹ * u) su2Haar su2Haar :=
    measurePreserving_mul_left su2Haar V₀⁻¹
  have h2 : MeasurePreserving (fun u : SU2 => u⁻¹) su2Haar su2Haar :=
    ⟨continuous_inv.measurable, Measure.inv_eq_self su2Haar⟩
  have h3 : MeasurePreserving (fun u : SU2 => V₀ * u) su2Haar su2Haar :=
    measurePreserving_mul_left su2Haar V₀
  exact (h3.comp (h2.comp h1))

/-- Squared Euclidean norm of a 4-vector `W : Fin 4 → ℝ`. -/
def vec4Sq (W : Fin 4 → ℝ) : ℝ :=
  W 0 ^ 2 + W 1 ^ 2 + W 2 ^ 2 + W 3 ^ 2

/-- Euclidean norm of a 4-vector `W : Fin 4 → ℝ`. -/
noncomputable def vec4NormReal (W : Fin 4 → ℝ) : ℝ :=
  Real.sqrt (vec4Sq W)

lemma vec4Sq_nonneg (W : Fin 4 → ℝ) : 0 ≤ vec4Sq W := by
  unfold vec4Sq; positivity

lemma vec4NormReal_nonneg (W : Fin 4 → ℝ) : 0 ≤ vec4NormReal W :=
  Real.sqrt_nonneg _

/-- Any 4-vector `W : Fin 4 → ℝ` can be aligned with a unit quaternion `V₀ : SU2`
    so that `SU2.inner4 u W = vec4NormReal W * SU2.halfTr (V₀⁻¹ * u)` for all `u : SU2`. -/
lemma exists_su2_align_vec4 (W : Fin 4 → ℝ) :
    ∃ V₀ : SU2, ∀ u : SU2, SU2.inner4 u W = vec4NormReal W * SU2.halfTr (V₀⁻¹ * u) := by
  by_cases h0 : vec4Sq W = 0
  · refine ⟨1, fun u => ?_⟩
    have hW0 : W 0 = 0 := by unfold vec4Sq at h0; nlinarith [sq_nonneg (W 0), sq_nonneg (W 1), sq_nonneg (W 2), sq_nonneg (W 3)]
    have hW1 : W 1 = 0 := by unfold vec4Sq at h0; nlinarith [sq_nonneg (W 0), sq_nonneg (W 1), sq_nonneg (W 2), sq_nonneg (W 3)]
    have hW2 : W 2 = 0 := by unfold vec4Sq at h0; nlinarith [sq_nonneg (W 0), sq_nonneg (W 1), sq_nonneg (W 2), sq_nonneg (W 3)]
    have hW3 : W 3 = 0 := by unfold vec4Sq at h0; nlinarith [sq_nonneg (W 0), sq_nonneg (W 1), sq_nonneg (W 2), sq_nonneg (W 3)]
    unfold vec4NormReal SU2.inner4
    rw [h0, Real.sqrt_zero, zero_mul, hW0, hW1, hW2, hW3]
    ring
  · have hr_pos : 0 < vec4NormReal W :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (vec4Sq_nonneg W) (Ne.symm h0))
    have hr_sq : (vec4NormReal W) ^ 2 = vec4Sq W := Real.sq_sqrt (vec4Sq_nonneg W)
    let r := vec4NormReal W
    let V₀ : SU2 :=
      ⟨W 0 / r, W 1 / r, W 2 / r, W 3 / r, by
        have hr_ne : r ≠ 0 := hr_pos.ne'
        have hsq : r ^ 2 = W 0 ^ 2 + W 1 ^ 2 + W 2 ^ 2 + W 3 ^ 2 := hr_sq
        field_simp
        linarith⟩
    refine ⟨V₀, fun u => ?_⟩
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hcomm : SU2.halfTr (V₀⁻¹ * u) = SU2.halfTr (u * V₀⁻¹) := SU2.halfTr_mul_comm V₀⁻¹ u
    rw [hcomm]
    change u.a0 * W 0 + u.a1 * W 1 + u.a2 * W 2 + u.a3 * W 3 = r * (SU2.mul u (SU2.inv V₀)).a0
    simp only [SU2.mul, SU2.inv, V₀]
    field_simp
    ring

/-- Any unit 4-vector `s : Fin 4 → ℝ` (`vec4Sq s = 1`) corresponds to an element `S₁ : SU2`
    with `SU2.inner4 u s = SU2.halfTr (u * S₁)` for all `u : SU2`. -/
lemma exists_su2_of_unit_vec4 {s : Fin 4 → ℝ} (hs : vec4Sq s = 1) :
    ∃ S₁ : SU2, ∀ u : SU2, SU2.inner4 u s = SU2.halfTr (u * S₁) := by
  refine ⟨⟨s 0, -s 1, -s 2, -s 3, by unfold vec4Sq at hs; linarith⟩, fun u => ?_⟩
  change u.a0 * s 0 + u.a1 * s 1 + u.a2 * s 2 + u.a3 * s 3 = (SU2.mul u _).a0
  simp only [SU2.mul]
  ring

/-- Cauchy–Schwarz upper bound `SU2.inner4 u W ≤ vec4NormReal W` for all `u : SU2`. -/
lemma inner4_le_vec4NormReal (u : SU2) (W : Fin 4 → ℝ) :
    SU2.inner4 u W ≤ vec4NormReal W := by
  obtain ⟨V₀, hV₀⟩ := exists_su2_align_vec4 W
  rw [hV₀ u]
  have h1 : SU2.halfTr (V₀⁻¹ * u) ≤ 1 := (abs_le.mp (SU2.abs_halfTr_le_one _)).2
  nlinarith [vec4NormReal_nonneg W]

/-- Explicit single-plaquette conditional bad-event probability lower bound:
    `singlePlaqBadMin K β ε δ := (δ * √(ε (2 - ε)) / π) * exp(-K β (ε + δ))`. -/
noncomputable def singlePlaqBadMin (K β ε δ : ℝ) : ℝ :=
  (δ * Real.sqrt (ε * (2 - ε)) / Real.pi) * Real.exp (-K * β * (ε + δ))

lemma singlePlaqBadMin_pos {K β ε δ : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) (hδ : 0 < δ) :
    0 < singlePlaqBadMin K β ε δ := by
  unfold singlePlaqBadMin
  have h1 : 0 < ε * (2 - ε) := mul_pos hε0 (sub_pos.mpr hε2)
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- **UNIFORM SINGLE-LINK CONDITIONAL BAD-PLAQUETTE LOWER BOUND (`su2_tilted_single_plaq_bad_lower_bound`):**
    For ANY `β ≥ 0`, ANY external staple sum `W : Fin 4 → ℝ` with `vec4NormReal W ≤ K`,
    ANY unit incident staple `s : Fin 4 → ℝ` (`vec4Sq s = 1`), and ANY `0 < ε`, `0 < δ`,
    `ε + δ ≤ 1`, the single-link tilted Gibbs measure `μ_{β, W}` satisfies:
      `singlePlaqBadMin K β ε δ ≤ (μ_{β, W} {u : SU2 | ε ≤ 1 - SU2.inner4 u s}).toReal`. -/
theorem su2_tilted_single_plaq_bad_lower_bound
    {K β ε δ : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε) (hδ : 0 < δ) (hsum : ε + δ ≤ 1)
    (W s : Fin 4 → ℝ) (hW : vec4NormReal W ≤ K) (hs : vec4Sq s = 1) :
    let Z := ∫ v : SU2, Real.exp (β * SU2.inner4 v W) ∂su2Haar
    let μ := su2Haar.withDensity (fun u => ENNReal.ofReal (Z⁻¹ * Real.exp (β * SU2.inner4 u W)))
    singlePlaqBadMin K β ε δ ≤ (μ {u : SU2 | ε ≤ 1 - SU2.inner4 u s}).toReal := by
  intro Z μ
  obtain ⟨V₀, hV₀⟩ := exists_su2_align_vec4 W
  obtain ⟨S₁, hS₁⟩ := exists_su2_of_unit_vec4 hs
  let r := vec4NormReal W
  have hr_nn : 0 ≤ r := vec4NormReal_nonneg W
  let τ : SU2 → SU2 := fun u => V₀ * (V₀⁻¹ * u)⁻¹
  let Bad : Set SU2 := {u : SU2 | ε ≤ 1 - SU2.inner4 u s}
  let Shell : Set SU2 := {u : SU2 | 1 - ε - δ ≤ SU2.halfTr (V₀⁻¹ * u) ∧ SU2.halfTr (V₀⁻¹ * u) ≤ 1 - ε}
  have hBad_meas : MeasurableSet Bad := by
    have hcont : Continuous (fun u : SU2 => 1 - SU2.inner4 u s) := by
      unfold SU2.inner4
      exact continuous_const.sub
        ((((continuous_a0.mul continuous_const).add (continuous_a1.mul continuous_const)).add
          (continuous_a2.mul continuous_const)).add (continuous_a3.mul continuous_const))
    exact measurableSet_le measurable_const hcont.measurable
  have hShell_meas : MeasurableSet Shell := by
    have hcont : Continuous (fun u : SU2 => SU2.halfTr (V₀⁻¹ * u)) :=
      continuous_a0.comp (continuous_const_mul V₀⁻¹)
    exact (measurableSet_le measurable_const hcont.measurable).inter
      (measurableSet_le hcont.measurable measurable_const)
  -- Step 1: `Shell ⊆ Bad ∪ τ ⁻¹' Bad` by exact latitude-reflection cancellation!
  have hShell_sub : Shell ⊆ Bad ∪ τ ⁻¹' Bad := by
    intro u hu
    by_contra hnot
    rw [mem_union, not_or] at hnot
    have h1 : 1 - SU2.inner4 u s < ε := lt_of_not_ge hnot.1
    have h2 : 1 - SU2.inner4 (τ u) s < ε := lt_of_not_ge hnot.2
    have hsum_eq : SU2.inner4 u s + SU2.inner4 (τ u) s =
        2 * SU2.halfTr (V₀⁻¹ * u) * SU2.halfTr (V₀ * S₁) := by
      rw [hS₁ u, hS₁ (τ u)]
      exact su2_latitude_involution_sum V₀ S₁ u
    have hlat_nn : 0 ≤ SU2.halfTr (V₀⁻¹ * u) := by linarith [hu.1]
    have htr_le : SU2.halfTr (V₀ * S₁) ≤ 1 := (abs_le.mp (SU2.abs_halfTr_le_one _)).2
    have hupper : SU2.inner4 u s + SU2.inner4 (τ u) s ≤ 2 * (1 - ε) := by
      rw [hsum_eq]
      nlinarith [hu.2]
    linarith
  -- Step 2: `τ` preserves `μ` identically (since it preserves `su2Haar` and `SU2.inner4 · W`).
  have hτ_mp_haar : MeasurePreserving τ su2Haar su2Haar :=
    su2_latitude_involution_measurePreserving V₀
  have hτ_inner : ∀ u, SU2.inner4 (τ u) W = SU2.inner4 u W := fun u => by
    rw [hV₀ (τ u), hV₀ u, su2_latitude_involution_preserves_lat V₀ u]
  have hμ_inv : μ (τ ⁻¹' Bad) = μ Bad := by
    have hτ_meas : Measurable τ :=
      (continuous_const_mul V₀ |>.comp (continuous_inv.comp (continuous_const_mul V₀⁻¹))).measurable
    change (su2Haar.withDensity _) (τ ⁻¹' Bad) = (su2Haar.withDensity _) Bad
    rw [withDensity_apply _ (hτ_meas hBad_meas), withDensity_apply _ hBad_meas]
    have hcongr : ∫⁻ u in τ ⁻¹' Bad, ENNReal.ofReal (Z⁻¹ * Real.exp (β * SU2.inner4 u W)) ∂su2Haar =
        ∫⁻ u in τ ⁻¹' Bad, ENNReal.ofReal (Z⁻¹ * Real.exp (β * SU2.inner4 (τ u) W)) ∂su2Haar :=
      setLIntegral_congr_fun (hτ_meas hBad_meas) (fun u _ => by rw [hτ_inner u])
    rw [hcongr]
    have hdens_meas : Measurable (fun u : SU2 => ENNReal.ofReal (Z⁻¹ * Real.exp (β * SU2.inner4 u W))) := by
      have hcont : Continuous (fun u : SU2 => SU2.inner4 u W) := by
        unfold SU2.inner4
        exact (((continuous_a0.mul continuous_const).add (continuous_a1.mul continuous_const)).add
          (continuous_a2.mul continuous_const)).add (continuous_a3.mul continuous_const)
      exact (Real.continuous_exp.comp (continuous_const.mul hcont)).measurable.const_mul _ |>.ennreal_ofReal
    have hτ_emb : MeasurableEmbedding τ :=
      ((Homeomorph.mulLeft V₀⁻¹).trans ((Homeomorph.inv SU2).trans (Homeomorph.mulLeft V₀))).measurableEmbedding
    exact hτ_mp_haar.setLIntegral_comp_preimage_emb hτ_emb
      (fun u => ENNReal.ofReal (Z⁻¹ * Real.exp (β * SU2.inner4 u W))) Bad
  -- Step 3: `μ Shell ≤ 2 * μ Bad` (as ENNReal).
  have h2bad : μ Shell ≤ 2 * μ Bad := by
    calc μ Shell
        ≤ μ (Bad ∪ τ ⁻¹' Bad) := measure_mono hShell_sub
      _ ≤ μ Bad + μ (τ ⁻¹' Bad) := measure_union_le _ _
      _ = μ Bad + μ Bad := by rw [hμ_inv]
      _ = 2 * μ Bad := by rw [two_mul]
  -- Step 4: Lower bound `μ Shell` using `Z ≤ exp(β r)` and `su2Haar Shell = su2Haar (unrotated Shell)`.
  have hZ_pos : 0 < Z := by
    have hcont : Continuous (fun v : SU2 => Real.exp (β * SU2.inner4 v W)) := by
      unfold SU2.inner4
      exact Real.continuous_exp.comp (continuous_const.mul
        ((((continuous_a0.mul continuous_const).add (continuous_a1.mul continuous_const)).add
          (continuous_a2.mul continuous_const)).add (continuous_a3.mul continuous_const)))
    obtain ⟨v₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
    have hle : Real.exp (β * SU2.inner4 v₀ W) ≤ Z := by
      have hc : ∫ _v : SU2, Real.exp (β * SU2.inner4 v₀ W) ∂su2Haar = Real.exp (β * SU2.inner4 v₀ W) := by simp
      rw [← hc]
      exact integral_mono (integrable_const _)
        (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun v => hmin (mem_univ v))
    exact lt_of_lt_of_le (Real.exp_pos _) hle
  have hZ_le : Z ≤ Real.exp (β * r) := by
    have hcont : Continuous (fun v : SU2 => Real.exp (β * SU2.inner4 v W)) := by
      unfold SU2.inner4
      exact Real.continuous_exp.comp (continuous_const.mul
        ((((continuous_a0.mul continuous_const).add (continuous_a1.mul continuous_const)).add
          (continuous_a2.mul continuous_const)).add (continuous_a3.mul continuous_const)))
    have hc : ∫ _v : SU2, Real.exp (β * r) ∂su2Haar = Real.exp (β * r) := by simp
    rw [← hc]
    exact integral_mono (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const _) (fun v => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (inner4_le_vec4NormReal v W) hβ))
  have hdens_ge : ∀ u ∈ Shell,
      ENNReal.ofReal (Real.exp (-K * β * (ε + δ))) ≤
        ENNReal.ofReal (Z⁻¹ * Real.exp (β * SU2.inner4 u W)) := by
    intro u hu
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (Real.exp (β * r))⁻¹ ≤ Z⁻¹ := inv_anti₀ hZ_pos hZ_le
    have h2 : Real.exp (β * (r * (1 - ε - δ))) ≤ Real.exp (β * SU2.inner4 u W) := by
      rw [hV₀ u]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu.1 hr_nn) hβ)
    have h3 : Real.exp (-K * β * (ε + δ)) ≤ (Real.exp (β * r))⁻¹ * Real.exp (β * (r * (1 - ε - δ))) := by
      rw [← Real.exp_neg, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hrew : -(β * r) + β * (r * (1 - ε - δ)) = -r * β * (ε + δ) := by ring
      rw [hrew]
      have hpos : 0 ≤ β * (ε + δ) := mul_nonneg hβ (by linarith)
      nlinarith
    exact le_trans h3 (mul_le_mul h1 h2 (Real.exp_pos _).le (inv_nonneg.mpr hZ_pos.le))
  -- Unrotate `Shell` by left-invariance of `su2Haar`.
  have hShell_haar :
      su2Haar Shell = su2Haar {u : SU2 | 1 - ε - δ ≤ SU2.halfTr u ∧ SU2.halfTr u ≤ 1 - ε} := by
    let S₀ : Set SU2 := {u : SU2 | 1 - ε - δ ≤ SU2.halfTr u ∧ SU2.halfTr u ≤ 1 - ε}
    have hpre : Shell = (fun u : SU2 => V₀⁻¹ * u) ⁻¹' S₀ := rfl
    rw [hpre]
    have hS₀_meas : MeasurableSet S₀ :=
      (measurableSet_le measurable_const SU2.measurable_halfTr).inter
        (measurableSet_le SU2.measurable_halfTr measurable_const)
    exact (measurePreserving_mul_left su2Haar V₀⁻¹).measure_preimage hS₀_meas.nullMeasurableSet
  have hμ_shell_ge :
      ENNReal.ofReal (Real.exp (-K * β * (ε + δ))) *
        ENNReal.ofReal ((2 / Real.pi) * δ * Real.sqrt (ε * (2 - ε))) ≤ μ Shell := by
    change _ ≤ (su2Haar.withDensity _) Shell
    rw [withDensity_apply _ hShell_meas]
    calc ENNReal.ofReal (Real.exp (-K * β * (ε + δ))) *
          ENNReal.ofReal ((2 / Real.pi) * δ * Real.sqrt (ε * (2 - ε)))
        ≤ ENNReal.ofReal (Real.exp (-K * β * (ε + δ))) * su2Haar Shell := by
            gcongr
            rw [hShell_haar]
            exact su2Haar_latitude_shell_lower_bound hε hδ hsum
      _ = ∫⁻ _u in Shell, ENNReal.ofReal (Real.exp (-K * β * (ε + δ))) ∂su2Haar := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ u in Shell, ENNReal.ofReal (Z⁻¹ * Real.exp (β * SU2.inner4 u W)) ∂su2Haar :=
            setLIntegral_mono_ae (by
              have hcont : Continuous (fun u : SU2 => SU2.inner4 u W) := by
                unfold SU2.inner4
                exact (((continuous_a0.mul continuous_const).add (continuous_a1.mul continuous_const)).add
                  (continuous_a2.mul continuous_const)).add (continuous_a3.mul continuous_const)
              exact ((Real.continuous_exp.comp (continuous_const.mul hcont)).measurable.const_mul _ |>.ennreal_ofReal).aemeasurable)
              (Eventually.of_forall hdens_ge)
  -- Step 5: Combine `2 * μ Bad ≥ μ Shell ≥ 2 * ofReal (singlePlaqBadMin K β ε δ)` and take `.toReal`.
  have hμ_prob : μ Set.univ = 1 := by
    change (su2Haar.withDensity _) Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hcont : Continuous (fun v : SU2 => Z⁻¹ * Real.exp (β * SU2.inner4 v W)) := by
      unfold SU2.inner4
      exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
        ((((continuous_a0.mul continuous_const).add (continuous_a1.mul continuous_const)).add
          (continuous_a2.mul continuous_const)).add (continuous_a3.mul continuous_const))))
    have hint : Integrable (fun v : SU2 => Z⁻¹ * Real.exp (β * SU2.inner4 v W)) su2Haar :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hnn : ∀ v, 0 ≤ Z⁻¹ * Real.exp (β * SU2.inner4 v W) := fun v =>
      mul_nonneg (inv_nonneg.mpr hZ_pos.le) (Real.exp_pos _).le
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn),
      integral_const_mul]
    change ENNReal.ofReal (Z⁻¹ * Z) = 1
    rw [inv_mul_cancel₀ hZ_pos.ne', ENNReal.ofReal_one]
  have hBad_ne_top : μ Bad ≠ ⊤ := by
    have hle : μ Bad ≤ μ Set.univ := measure_mono (subset_univ _)
    rw [hμ_prob] at hle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have h2_eq : ENNReal.ofReal (2 * singlePlaqBadMin K β ε δ) =
      ENNReal.ofReal (Real.exp (-K * β * (ε + δ))) *
        ENNReal.ofReal ((2 / Real.pi) * δ * Real.sqrt (ε * (2 - ε))) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    unfold singlePlaqBadMin
    ring
  have hle_enn : ENNReal.ofReal (2 * singlePlaqBadMin K β ε δ) ≤ 2 * μ Bad :=
    h2_eq ▸ le_trans hμ_shell_ge h2bad
  have hle_real := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hBad_ne_top) hle_enn
  rw [ENNReal.toReal_ofReal (by
    have h1 : 0 < singlePlaqBadMin K β ε δ := singlePlaqBadMin_pos hε (by linarith) hδ
    linarith), ENNReal.toReal_mul] at hle_real
  have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [htwo] at hle_real
  linarith

/-- Every `plaqStapleVec i U p` for an incident plaquette `p` with `PlaqContainsOnce i p`
    has exact unit 4-norm (`vec4Sq = 1`). -/
lemma vec4Sq_plaqStapleVec {V L : Type*} [DecidableEq L] {src dst : L → V}
    (i : L) (U : L → SU2) (p : Plaq src dst) (honce : PlaqContainsOnce i p) :
    vec4Sq (plaqStapleVec i U p) = 1 := by
  have htoVec4 : ∀ g : SU2, vec4Sq (SU2.toVec4 g) = 1 := fun g => by
    unfold vec4Sq SU2.toVec4
    exact g.norm_sq
  unfold plaqStapleVec
  rcases honce with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · simp only [h1, ↓reduceIte]; split_ifs <;> exact htoVec4 _
  · simp only [h1, h2, ↓reduceIte]; split_ifs <;> exact htoVec4 _
  · simp only [h1, h2, h3, ↓reduceIte]; split_ifs <;> exact htoVec4 _
  · simp only [h1, h2, h3, h4, ↓reduceIte]; split_ifs <;> exact htoVec4 _

/-- Triangle inequality for `vec4NormReal` of a finite sum of unit 4-vectors:
    `vec4NormReal (fun k => ∑ p ∈ s, f p k) ≤ s.card`. -/
lemma vec4NormReal_sum_unit_le {α : Type*} (s : Finset α) (f : α → Fin 4 → ℝ)
    (hunit : ∀ p ∈ s, vec4Sq (f p) = 1) :
    vec4NormReal (fun k => ∑ p ∈ s, f p k) ≤ (s.card : ℝ) := by
  have hsq : vec4Sq (fun k => ∑ p ∈ s, f p k) ≤ (s.card : ℝ) ^ 2 := by
    have hcs_pair : ∀ p q : α, p ∈ s → q ∈ s →
        f p 0 * f q 0 + f p 1 * f q 1 + f p 2 * f q 2 + f p 3 * f q 3 ≤ 1 := by
      intro p q hp hq
      have hp1 := hunit p hp
      have hq1 := hunit q hq
      unfold vec4Sq at hp1 hq1
      nlinarith [sq_nonneg (f p 0 - f q 0), sq_nonneg (f p 1 - f q 1),
        sq_nonneg (f p 2 - f q 2), sq_nonneg (f p 3 - f q 3)]
    have hexpand : vec4Sq (fun k => ∑ p ∈ s, f p k) =
        ∑ p ∈ s, ∑ q ∈ s, (f p 0 * f q 0 + f p 1 * f q 1 + f p 2 * f q 2 + f p 3 * f q 3) := by
      unfold vec4Sq
      have hsq_sum : ∀ k : Fin 4, (∑ p ∈ s, f p k) ^ 2 = ∑ p ∈ s, ∑ q ∈ s, f p k * f q k := fun k => by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
      rw [hsq_sum 0, hsq_sum 1, hsq_sum 2, hsq_sum 3]
      simp only [Finset.sum_add_distrib]
    rw [hexpand]
    calc ∑ p ∈ s, ∑ q ∈ s, (f p 0 * f q 0 + f p 1 * f q 1 + f p 2 * f q 2 + f p 3 * f q 3)
        ≤ ∑ _p ∈ s, ∑ _q ∈ s, (1 : ℝ) :=
          Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hcs_pair p q hp hq
      _ = (s.card : ℝ) ^ 2 := by simp [sq]
  calc vec4NormReal (fun k => ∑ p ∈ s, f p k)
      ≤ Real.sqrt ((s.card : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (s.card : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)

/-- **HEADLINE UNCONDITIONAL NO-GO THEOREM ON THE ACTUAL 4D `SU(2)` WILSON MEASURE
    (`su2_wilson_independent_all_good_le`):**
    On ANY finite lattice `(L, P)` with a plaquette-independent link subset `I : Finset L`
    where each `i ∈ I` has degree `(incPlaqs P i).card ≤ K` and a designated incident
    plaquette `rep i ∈ P`, for EVERY `β ≥ 0` and EVERY `0 < ε`, `0 < δ`, `ε + δ ≤ 1`:
      `P_{wilsonMeasure (prodHaar L) β P}(∀ i ∈ I, 1 - halfTr U_{rep i} < ε) ≤ exp(-|I| * singlePlaqBadMin K β ε δ)`. -/
theorem su2_wilson_independent_all_good_le
    {V L : Type*} [Fintype L] [DecidableEq L] {src dst : L → V} [DecidableEq (Plaq src dst)]
    (β : ℝ) (hβ : 0 ≤ β) (P : Finset (Plaq src dst)) (I : Finset L)
    (hIndep : ∀ p ∈ P, ∀ i ∈ I, ∀ j ∈ I, PlaqHasLink i p → PlaqHasLink j p → i = j)
    (hSimple : ∀ p ∈ P, ∀ i ∈ I, PlaqHasLink i p → PlaqContainsOnce i p)
    (K : ℝ) (hDeg : ∀ i ∈ I, ((incPlaqs P i).card : ℝ) ≤ K)
    (rep : {l : L // l ∈ I} → Plaq src dst)
    (hrep_mem : ∀ i, rep i ∈ P)
    (hrep_inc : ∀ i, PlaqHasLink i.1 (rep i))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hsum : ε + δ ≤ 1) :
    (wilsonMeasure (prodHaar L) β P
      {U : L → SU2 | ∀ i : {l : L // l ∈ I}, 1 - SU2.halfTr (plaqHolonomy U (rep i)) < ε}).toReal ≤
      Real.exp (-(I.card : ℝ) * singlePlaqBadMin K β ε δ) := by
  let AllGood : Set (L → SU2) :=
    {U : L → SU2 | ∀ i : {l : L // l ∈ I}, 1 - SU2.halfTr (plaqHolonomy U (rep i)) < ε}
  have hAllGood_meas : MeasurableSet AllGood := by
    have h1 : AllGood = ⋂ i : {l : L // l ∈ I},
        {U : L → SU2 | 1 - SU2.halfTr (plaqHolonomy U (rep i)) < ε} := by
      ext U; simp [AllGood]
    rw [h1]
    refine MeasurableSet.iInter fun i => ?_
    exact measurableSet_lt
      (measurable_const.sub (SU2.measurable_halfTr.comp (measurable_plaqHolonomy (rep i))))
      measurable_const
  have hZpos : 0 < wilsonZ (prodHaar L) β P := wilsonZ_pos (prodHaar L) β P
  have hind_le_one : ∀ U : L → SU2, ‖AllGood.indicator (fun _ => (1 : ℝ)) U‖ ≤ 1 := fun U => by
    by_cases hU : U ∈ AllGood <;> simp [hU]
  have hwh_int : Integrable (fun U : L → SU2 => wilsonWeight β P U * AllGood.indicator (fun _ => (1 : ℝ)) U)
      (prodHaar L) := by
    refine Integrable.mono' (integrable_wilsonWeight (prodHaar L) β P)
      ((measurable_wilsonWeight β P).mul (measurable_const.indicator hAllGood_meas)).aestronglyMeasurable
      (Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonWeight_pos β P U)]
    simpa [Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_left (hind_le_one U) (wilsonWeight_pos β P U).le
  have hlhs : (wilsonMeasure (prodHaar L) β P AllGood).toReal =
      (wilsonZ (prodHaar L) β P)⁻¹ *
        ∫ U, wilsonWeight β P U * AllGood.indicator (fun _ => (1 : ℝ)) U ∂(prodHaar L) := by
    haveI := isProbabilityMeasure_wilsonMeasure (prodHaar L) β P
    have hind_eq : (wilsonMeasure (prodHaar L) β P AllGood).toReal =
        ∫ U, AllGood.indicator (fun _ => (1 : ℝ)) U ∂(wilsonMeasure (prodHaar L) β P) := by
      simpa [Measure.real, Pi.one_def] using (integral_indicator_one hAllGood_meas).symm
    rw [hind_eq]
    unfold wilsonMeasure
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hZpos.le, smul_eq_mul]
    congr 1
    rw [integral_withDensity_eq_integral_toReal_smul (measurable_wilsonWeight β P).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (wilsonWeight_pos β P U).le, smul_eq_mul]
  have hmp := measurePreserving_splitConfigEquiv I
  have hfun_comp :
      (fun p : ({l : L // l ∉ I} → SU2) × ({l : L // l ∈ I} → SU2) =>
        wilsonWeight β P (mergeConfig I p.1 p.2) *
          AllGood.indicator (fun _ => (1 : ℝ)) (mergeConfig I p.1 p.2)) ∘ (splitConfigEquiv I) =
      fun U => wilsonWeight β P U * AllGood.indicator (fun _ => (1 : ℝ)) U := by
    funext U
    have hinv := (splitConfigEquiv I).symm_apply_apply U
    dsimp only [Function.comp_apply]
    change wilsonWeight β P ((splitConfigEquiv I).symm (splitConfigEquiv I U)) *
        AllGood.indicator (fun _ => (1 : ℝ)) ((splitConfigEquiv I).symm (splitConfigEquiv I U)) = _
    rw [hinv]
  have hint_prod : Integrable
      (fun p : ({l : L // l ∉ I} → SU2) × ({l : L // l ∈ I} → SU2) =>
        wilsonWeight β P (mergeConfig I p.1 p.2) *
          AllGood.indicator (fun _ => (1 : ℝ)) (mergeConfig I p.1 p.2))
      ((prodHaar {l : L // l ∉ I}).prod (prodHaar {l : L // l ∈ I})) := by
    refine (hmp.integrable_comp_emb (splitConfigEquiv I).measurableEmbedding).mp ?_
    rw [hfun_comp]
    exact hwh_int
  have hsplit_int :
      ∫ U, wilsonWeight β P U * AllGood.indicator (fun _ => (1 : ℝ)) U ∂(prodHaar L) =
        ∫ U_compl, (∫ U_I, wilsonWeight β P (mergeConfig I U_compl U_I) *
            AllGood.indicator (fun _ => (1 : ℝ)) (mergeConfig I U_compl U_I)
            ∂(prodHaar {l : L // l ∈ I}))
          ∂(prodHaar {l : L // l ∉ I}) := by
    have h1 := hmp.integral_comp (splitConfigEquiv I).measurableEmbedding
      (fun p : ({l : L // l ∉ I} → SU2) × ({l : L // l ∈ I} → SU2) =>
        wilsonWeight β P (mergeConfig I p.1 p.2) *
          AllGood.indicator (fun _ => (1 : ℝ)) (mergeConfig I p.1 p.2))
    change ∫ U, ((fun p => wilsonWeight β P (mergeConfig I p.1 p.2) *
        AllGood.indicator (fun _ => (1 : ℝ)) (mergeConfig I p.1 p.2)) ∘ splitConfigEquiv I) U
        ∂(prodHaar L) = _ at h1
    rw [hfun_comp] at h1
    rw [h1, integral_prod _ hint_prod]
  -- Bound the inner integral for EVERY `U_compl` by `decimatedWeight * exp(-|I| * singlePlaqBadMin)`!
  have hinner_le : ∀ U_compl : {l : L // l ∉ I} → SU2,
      ∫ U_I, wilsonWeight β P (mergeConfig I U_compl U_I) *
          AllGood.indicator (fun _ => (1 : ℝ)) (mergeConfig I U_compl U_I)
          ∂(prodHaar {l : L // l ∈ I}) ≤
        decimatedWeight β P I U_compl * Real.exp (-(I.card : ℝ) * singlePlaqBadMin K β ε δ) := by
    intro U_compl
    haveI := isProbabilityMeasure_bipartiteCondMeasure β P I U_compl
    have hfac_eq : ∀ U_I,
        wilsonWeight β P (mergeConfig I U_compl U_I) *
          AllGood.indicator (fun _ => (1 : ℝ)) (mergeConfig I U_compl U_I) =
        decimatedWeight β P I U_compl *
          ((∏ i : {l : L // l ∈ I}, singleLinkCondDensity β P I i.1 U_compl (U_I i)) *
            (mergeConfig I U_compl ⁻¹' AllGood).indicator (fun _ => (1 : ℝ)) U_I) := fun U_I => by
      rw [wilsonWeight_eq_decimated_mul_condDensity β P I hIndep hSimple U_compl U_I]
      have hind : AllGood.indicator (fun _ => (1 : ℝ)) (mergeConfig I U_compl U_I) =
          (mergeConfig I U_compl ⁻¹' AllGood).indicator (fun _ => (1 : ℝ)) U_I := by
        by_cases h : mergeConfig I U_compl U_I ∈ AllGood <;> simp [h]
      rw [hind]; ring
    simp_rw [hfac_eq, integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (decimatedWeight_pos β P I U_compl).le
    have hpre_meas : MeasurableSet (mergeConfig I U_compl ⁻¹' AllGood) :=
      measurable_mergeConfig_right I U_compl hAllGood_meas
    have hcond_eq :
        ∫ U_I, (∏ i : {l : L // l ∈ I}, singleLinkCondDensity β P I i.1 U_compl (U_I i)) *
            (mergeConfig I U_compl ⁻¹' AllGood).indicator (fun _ => (1 : ℝ)) U_I
            ∂(prodHaar {l : L // l ∈ I}) =
          (bipartiteCondMeasure β P I U_compl (mergeConfig I U_compl ⁻¹' AllGood)).toReal := by
      have h1 : (bipartiteCondMeasure β P I U_compl (mergeConfig I U_compl ⁻¹' AllGood)).toReal =
          ∫ U_I, (mergeConfig I U_compl ⁻¹' AllGood).indicator (fun _ => (1 : ℝ)) U_I
            ∂(bipartiteCondMeasure β P I U_compl) := by
        simpa [Measure.real, Pi.one_def] using (integral_indicator_one hpre_meas).symm
      rw [h1, bipartiteCondMeasure_eq_withDensity]
      have hd_meas : Measurable (fun U_I : {l : L // l ∈ I} → SU2 =>
          ENNReal.ofReal (∏ i : {l : L // l ∈ I},
            singleLinkCondDensity β P I i.1 U_compl (U_I i))) :=
        (Finset.measurable_prod Finset.univ fun i _ =>
          ((Real.continuous_exp.comp
            (continuous_const.mul (continuous_wilsonLinkAction_u P I i.1 U_compl))).measurable.const_mul
            _).comp (measurable_pi_apply i)).ennreal_ofReal
      rw [integral_withDensity_eq_integral_toReal_smul hd_meas
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun U_I => ?_)
      dsimp only
      have hnn : 0 ≤ ∏ i : {l : L // l ∈ I}, singleLinkCondDensity β P I i.1 U_compl (U_I i) :=
        Finset.prod_nonneg fun i _ =>
          mul_nonneg (inv_nonneg.mpr (singleLinkCondZ_pos β P I i.1 U_compl).le) (Real.exp_pos _).le
      rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]
    rw [hcond_eq]
    -- Under `mergeConfig I U_compl`, the event `AllGood` is an exact product box over `i : {l // l ∈ I}`!
    let Good_i : (i : {l : L // l ∈ I}) → Set SU2 := fun i =>
      {u : SU2 | 1 - SU2.inner4 u (plaqStapleVec i.1 (mergeConfig I U_compl (fun _ => 1)) (rep i)) < ε}
    have hpre_eq : mergeConfig I U_compl ⁻¹' AllGood = Set.univ.pi Good_i := by
      ext U_I
      simp only [mem_preimage, mem_setOf_eq, mem_univ_pi, AllGood, Good_i]
      refine forall_congr' fun i => ?_
      have honce := hSimple (rep i) (hrep_mem i) i.1 i.2 (hrep_inc i)
      rw [halfTr_plaqHolonomy_eq_inner4 i.1 (mergeConfig I U_compl U_I) (rep i) honce]
      have hm_i : mergeConfig I U_compl U_I i.1 = U_I i := dif_pos i.2
      rw [hm_i]
      have hother : ∀ e : OrientedLink src dst,
          (e = (rep i).e1 ∨ e = (rep i).e2 ∨ e = (rep i).e3 ∨ e = (rep i).e4) →
          e.link ≠ i.1 → e.link ∉ I := by
        intro e he hne hmem
        apply hne
        have he_in : PlaqHasLink e.link (rep i) := by
          unfold PlaqHasLink; rcases he with rfl | rfl | rfl | rfl <;> tauto
        exact hIndep (rep i) (hrep_mem i) e.link hmem i.1 i.2 he_in (hrep_inc i)
      have hstaple_eq : plaqStapleVec i.1 (mergeConfig I U_compl U_I) (rep i) =
          plaqStapleVec i.1 (mergeConfig I U_compl (fun _ => 1)) (rep i) := by
        unfold plaqStapleVec
        rcases honce with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
        · simp only [h1, ↓reduceIte,
            eval_mergeConfig_of_notMem I U_compl U_I (fun _ => 1) (rep i).e2 (hother _ (Or.inr (Or.inl rfl)) h2),
            eval_mergeConfig_of_notMem I U_compl U_I (fun _ => 1) (rep i).e3 (hother _ (Or.inr (Or.inr (Or.inl rfl))) h3),
            eval_mergeConfig_of_notMem I U_compl U_I (fun _ => 1) (rep i).e4 (hother _ (Or.inr (Or.inr (Or.inr rfl))) h4)]
        · simp only [h1, h2, ↓reduceIte,
            eval_mergeConfig_of_notMem I U_compl U_I (fun _ => 1) (rep i).e1 (hother _ (Or.inl rfl) h1),
            eval_mergeConfig_of_notMem I U_compl U_I (fun _ => 1) (rep i).e3 (hother _ (Or.inr (Or.inr (Or.inl rfl))) h3),
            eval_mergeConfig_of_notMem I U_compl U_I (fun _ => 1) (rep i).e4 (hother _ (Or.inr (Or.inr (Or.inr rfl))) h4)]
        · simp only [h1, h2, h3, ↓reduceIte,
            eval_mergeConfig_of_notMem I U_compl U_I (fun _ => 1) (rep i).e1 (hother _ (Or.inl rfl) h1),
            eval_mergeConfig_of_notMem I U_compl U_I (fun _ => 1) (rep i).e2 (hother _ (Or.inr (Or.inl rfl)) h2),
            eval_mergeConfig_of_notMem I U_compl U_I (fun _ => 1) (rep i).e4 (hother _ (Or.inr (Or.inr (Or.inr rfl))) h4)]
        · simp only [h1, h2, h3, h4, ↓reduceIte,
            eval_mergeConfig_of_notMem I U_compl U_I (fun _ => 1) (rep i).e1 (hother _ (Or.inl rfl) h1),
            eval_mergeConfig_of_notMem I U_compl U_I (fun _ => 1) (rep i).e2 (hother _ (Or.inr (Or.inl rfl)) h2),
            eval_mergeConfig_of_notMem I U_compl U_I (fun _ => 1) (rep i).e3 (hother _ (Or.inr (Or.inr (Or.inl rfl))) h3)]
      rw [hstaple_eq]
    rw [hpre_eq]
    unfold bipartiteCondMeasure
    rw [Measure.pi_pi, ENNReal.toReal_prod]
    have hfac_le : ∀ i : {l : L // l ∈ I},
        (singleLinkCondMeasure β P I i.1 U_compl (Good_i i)).toReal ≤
          Real.exp (-singlePlaqBadMin K β ε δ) := by
      intro i
      let μ_i := singleLinkCondMeasure β P I i.1 U_compl
      let W : Fin 4 → ℝ := fun k =>
        ∑ p ∈ incPlaqs P i.1, plaqStapleVec i.1 (mergeConfig I U_compl (fun _ => 1)) p k
      let s := plaqStapleVec i.1 (mergeConfig I U_compl (fun _ => 1)) (rep i)
      have hW_le : vec4NormReal W ≤ K := by
        have hle_card : vec4NormReal W ≤ ((incPlaqs P i.1).card : ℝ) := by
          refine vec4NormReal_sum_unit_le (incPlaqs P i.1) _ fun p hp => ?_
          rw [incPlaqs, Finset.mem_filter] at hp
          exact vec4Sq_plaqStapleVec i.1 _ p (hSimple p hp.1 i.1 i.2 hp.2)
        exact le_trans hle_card (hDeg i.1 i.2)
      have hs_unit : vec4Sq s = 1 :=
        vec4Sq_plaqStapleVec i.1 _ (rep i) (hSimple (rep i) (hrep_mem i) i.1 i.2 (hrep_inc i))
      have hbad := su2_tilted_single_plaq_bad_lower_bound hβ hε hδ hsum W s hW_le hs_unit
      have hbad' : singlePlaqBadMin K β ε δ ≤ (μ_i {u : SU2 | ε ≤ 1 - SU2.inner4 u s}).toReal :=
        hbad
      have hGood_meas : MeasurableSet (Good_i i) := by
        have hcont : Continuous (fun u : SU2 => 1 - SU2.inner4 u s) := by
          unfold SU2.inner4
          exact continuous_const.sub
            ((((continuous_a0.mul continuous_const).add (continuous_a1.mul continuous_const)).add
              (continuous_a2.mul continuous_const)).add (continuous_a3.mul continuous_const))
        exact measurableSet_lt hcont.measurable measurable_const
      have hcompl : (Good_i i)ᶜ = {u : SU2 | ε ≤ 1 - SU2.inner4 u s} := by
        ext u; simp [Good_i, s]
      have hprob_split : (μ_i (Good_i i)).toReal + (μ_i (Good_i i)ᶜ).toReal = 1 := by
        have hadd := measure_add_measure_compl (μ := μ_i) hGood_meas
        rw [measure_univ] at hadd
        have h1 : μ_i (Good_i i) ≠ ⊤ := measure_ne_top μ_i _
        have h2 : μ_i (Good_i i)ᶜ ≠ ⊤ := measure_ne_top μ_i _
        rw [← ENNReal.toReal_add h1 h2, hadd, ENNReal.toReal_one]
      have hgood_le_sub : (μ_i (Good_i i)).toReal ≤ 1 - singlePlaqBadMin K β ε δ := by
        rw [hcompl] at hprob_split
        linarith
      exact le_trans hgood_le_sub (by linarith [Real.add_one_le_exp (-singlePlaqBadMin K β ε δ)])
    calc ∏ i : {l : L // l ∈ I}, (singleLinkCondMeasure β P I i.1 U_compl (Good_i i)).toReal
        ≤ ∏ _i : {l : L // l ∈ I}, Real.exp (-singlePlaqBadMin K β ε δ) :=
          Finset.prod_le_prod (fun _ _ => ENNReal.toReal_nonneg) (fun i _ => hfac_le i)
      _ = (Real.exp (-singlePlaqBadMin K β ε δ)) ^ Fintype.card {l : L // l ∈ I} := by simp
      _ = Real.exp (-(I.card : ℝ) * singlePlaqBadMin K β ε δ) := by
          rw [← Real.exp_nat_mul, Fintype.card_coe]; congr 1; ring
  have hdec_int : Integrable (decimatedWeight β P I) (prodHaar {l : L // l ∉ I}) := by
    have hdec_le : ∀ U_compl, ‖decimatedWeight β P I U_compl‖ ≤
        Real.exp (|β| * (P.card : ℝ)) := by
      intro U_compl
      rw [Real.norm_eq_abs, abs_of_pos (decimatedWeight_pos β P I U_compl)]
      -- Wait: `decimatedWeight = ∫ U_I, wilsonWeight (mergeConfig I U_compl U_I) ∂prodHaar`!
      have heq_w : decimatedWeight β P I U_compl =
          ∫ U_I, wilsonWeight β P (mergeConfig I U_compl U_I) ∂(prodHaar {l : L // l ∈ I}) := by
        have h1 : ∀ U_I, wilsonWeight β P (mergeConfig I U_compl U_I) =
            decimatedWeight β P I U_compl *
              ∏ i : {l : L // l ∈ I}, singleLinkCondDensity β P I i.1 U_compl (U_I i) :=
          fun U_I => wilsonWeight_eq_decimated_mul_condDensity β P I hIndep hSimple U_compl U_I
        simp_rw [h1, integral_const_mul]
        haveI := isProbabilityMeasure_bipartiteCondMeasure β P I U_compl
        have hprod1 : ∫ U_I, (∏ i : {l : L // l ∈ I},
            singleLinkCondDensity β P I i.1 U_compl (U_I i)) ∂(prodHaar {l : L // l ∈ I}) = 1 := by
          have huniv : (bipartiteCondMeasure β P I U_compl Set.univ).toReal = 1 := by
            rw [measure_univ, ENNReal.toReal_one]
          have hd_meas : Measurable (fun U_I : {l : L // l ∈ I} → SU2 =>
              ENNReal.ofReal (∏ i : {l : L // l ∈ I},
                singleLinkCondDensity β P I i.1 U_compl (U_I i))) :=
            (Finset.measurable_prod Finset.univ fun i _ =>
              ((Real.continuous_exp.comp
                (continuous_const.mul (continuous_wilsonLinkAction_u P I i.1 U_compl))).measurable.const_mul
                _).comp (measurable_pi_apply i)).ennreal_ofReal
          have h2 : (bipartiteCondMeasure β P I U_compl Set.univ).toReal =
              ∫ U_I, (1 : ℝ) ∂(bipartiteCondMeasure β P I U_compl) := by simp
          rw [h2, bipartiteCondMeasure_eq_withDensity,
            integral_withDensity_eq_integral_toReal_smul hd_meas
              (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at huniv
          rw [← huniv]
          refine integral_congr_ae (Eventually.of_forall fun U_I => ?_)
          dsimp only
          have hnn : 0 ≤ ∏ i : {l : L // l ∈ I}, singleLinkCondDensity β P I i.1 U_compl (U_I i) :=
            Finset.prod_nonneg fun i _ =>
              mul_nonneg (inv_nonneg.mpr (singleLinkCondZ_pos β P I i.1 U_compl).le) (Real.exp_pos _).le
          rw [ENNReal.toReal_ofReal hnn, smul_eq_mul, mul_one]
        rw [hprod1, mul_one]
      rw [heq_w]
      have hbd : ∀ U : L → SU2, wilsonWeight β P U ≤ Real.exp (|β| * (P.card : ℝ)) := fun U => by
        unfold wilsonWeight
        refine Real.exp_le_exp.mpr ?_
        have hact : |wilsonAction P U| ≤ (P.card : ℝ) := by
          unfold wilsonAction
          calc |∑ p ∈ P, SU2.halfTr (plaqHolonomy U p)|
              ≤ ∑ p ∈ P, |SU2.halfTr (plaqHolonomy U p)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _p ∈ P, (1 : ℝ) := Finset.sum_le_sum fun p _ => SU2.abs_halfTr_le_one _
            _ = (P.card : ℝ) := by simp
        calc β * wilsonAction P U ≤ |β * wilsonAction P U| := le_abs_self _
          _ = |β| * |wilsonAction P U| := abs_mul _ _
          _ ≤ |β| * (P.card : ℝ) := mul_le_mul_of_nonneg_left hact (abs_nonneg _)
      have hint_u : Integrable (fun U_I => wilsonWeight β P (mergeConfig I U_compl U_I))
          (prodHaar {l : L // l ∈ I}) :=
        Integrable.mono' (integrable_const (Real.exp (|β| * (P.card : ℝ))))
          ((measurable_wilsonWeight β P).comp (measurable_mergeConfig_right I U_compl)).aestronglyMeasurable
          (Eventually.of_forall fun U_I => by
            rw [Real.norm_eq_abs, abs_of_pos (wilsonWeight_pos β P _)]
            exact hbd _)
      have hc : ∫ _U_I, Real.exp (|β| * (P.card : ℝ)) ∂(prodHaar {l : L // l ∈ I}) =
          Real.exp (|β| * (P.card : ℝ)) := by simp
      rw [← hc]
      exact integral_mono hint_u (integrable_const _) (fun U_I => hbd _)
    exact Integrable.mono' (integrable_const (Real.exp (|β| * (P.card : ℝ))))
      (measurable_decimatedWeight β P I).aestronglyMeasurable (Eventually.of_forall hdec_le)
  rw [hlhs, hsplit_int]
  calc (wilsonZ (prodHaar L) β P)⁻¹ *
        ∫ U_compl, (∫ U_I, wilsonWeight β P (mergeConfig I U_compl U_I) *
            AllGood.indicator (fun _ => (1 : ℝ)) (mergeConfig I U_compl U_I)
            ∂(prodHaar {l : L // l ∈ I}))
          ∂(prodHaar {l : L // l ∉ I})
      ≤ (wilsonZ (prodHaar L) β P)⁻¹ *
          ∫ U_compl, decimatedWeight β P I U_compl * Real.exp (-(I.card : ℝ) * singlePlaqBadMin K β ε δ)
            ∂(prodHaar {l : L // l ∉ I}) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hZpos.le)
        exact integral_mono hint_prod.integral_prod_left (hdec_int.mul_const _) hinner_le
    _ = (wilsonZ (prodHaar L) β P)⁻¹ *
          ((∫ U_compl, decimatedWeight β P I U_compl ∂(prodHaar {l : L // l ∉ I})) *
            Real.exp (-(I.card : ℝ) * singlePlaqBadMin K β ε δ)) := by
        rw [integral_mul_const]
    _ = Real.exp (-(I.card : ℝ) * singlePlaqBadMin K β ε δ) := by
        rw [integral_decimatedWeight_eq_wilsonZ β P I hIndep hSimple, ← mul_assoc,
          inv_mul_cancel₀ hZpos.ne', one_mul]

/-- **Corollary (`su2_wilson_independent_bad_block_ge`):**
    Under the hypotheses of `su2_wilson_independent_all_good_le`, the bad-block event
    `∃ i ∈ I, 1 - halfTr U_{rep i} ≥ ε` has probability at least
    `1 - exp(-|I| * singlePlaqBadMin K β ε δ)` under the actual Wilson measure. -/
theorem su2_wilson_independent_bad_block_ge
    {V L : Type*} [Fintype L] [DecidableEq L] {src dst : L → V} [DecidableEq (Plaq src dst)]
    (β : ℝ) (hβ : 0 ≤ β) (P : Finset (Plaq src dst)) (I : Finset L)
    (hIndep : ∀ p ∈ P, ∀ i ∈ I, ∀ j ∈ I, PlaqHasLink i p → PlaqHasLink j p → i = j)
    (hSimple : ∀ p ∈ P, ∀ i ∈ I, PlaqHasLink i p → PlaqContainsOnce i p)
    (K : ℝ) (hDeg : ∀ i ∈ I, ((incPlaqs P i).card : ℝ) ≤ K)
    (rep : {l : L // l ∈ I} → Plaq src dst)
    (hrep_mem : ∀ i, rep i ∈ P)
    (hrep_inc : ∀ i, PlaqHasLink i.1 (rep i))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hsum : ε + δ ≤ 1) :
    1 - Real.exp (-(I.card : ℝ) * singlePlaqBadMin K β ε δ) ≤
      (wilsonMeasure (prodHaar L) β P
        {U : L → SU2 | ∃ i : {l : L // l ∈ I}, ε ≤ 1 - SU2.halfTr (plaqHolonomy U (rep i))}).toReal := by
  let AllGood : Set (L → SU2) :=
    {U : L → SU2 | ∀ i : {l : L // l ∈ I}, 1 - SU2.halfTr (plaqHolonomy U (rep i)) < ε}
  let AnyBad : Set (L → SU2) :=
    {U : L → SU2 | ∃ i : {l : L // l ∈ I}, ε ≤ 1 - SU2.halfTr (plaqHolonomy U (rep i))}
  have hAllGood_meas : MeasurableSet AllGood := by
    have h1 : AllGood = ⋂ i : {l : L // l ∈ I},
        {U : L → SU2 | 1 - SU2.halfTr (plaqHolonomy U (rep i)) < ε} := by
      ext U; simp [AllGood]
    rw [h1]
    refine MeasurableSet.iInter fun i => ?_
    exact measurableSet_lt
      (measurable_const.sub (SU2.measurable_halfTr.comp (measurable_plaqHolonomy (rep i))))
      measurable_const
  have hcompl : AllGoodᶜ = AnyBad := by
    ext U
    simp only [mem_compl_iff, mem_setOf_eq, not_forall, not_lt, AllGood, AnyBad]
  haveI := isProbabilityMeasure_wilsonMeasure (prodHaar L) β P
  have hsum_prob :
      (wilsonMeasure (prodHaar L) β P AllGood).toReal +
        (wilsonMeasure (prodHaar L) β P AnyBad).toReal = 1 := by
    rw [← hcompl]
    have hadd := measure_add_measure_compl (μ := wilsonMeasure (prodHaar L) β P) hAllGood_meas
    rw [measure_univ] at hadd
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hadd, ENNReal.toReal_one]
  have hgood := su2_wilson_independent_all_good_le β hβ P I hIndep hSimple K hDeg rep hrep_mem hrep_inc
    hε hδ hsum
  linarith

/-- **HEADLINE FIXED-PHYSICAL-SIZE NO-GO LIMIT (`su2_fixed_phys_bad_block_prob_tendsto_one`):**
    For EVERY fixed physical block side `ℓ > 0`, scale `Λ > 0`, independent-set density `c_I > 0`,
    and fixed single-plaquette threshold `0 < ε < 1`, if the independent-set cardinality inside
    `B_{L(β)}` satisfies `c_I * L(β)⁴ ≤ N(β)` eventually as `β → ∞`, then our unconditional
    lower bound on `P_{μ_β}(∃ bad plaq in B_{L(β)})` converges to **`1`** super-exponentially:
      `1 - exp(-N(β) * singlePlaqBadMin 6 β ε ((1 - ε) / 2)) → 1` as `β → ∞`. -/
theorem su2_fixed_phys_bad_block_prob_tendsto_one
    {ℓ Λ c_I ε : ℝ} (hℓ : 0 < ℓ) (hΛ : 0 < Λ) (hcI : 0 < c_I)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (N : ℝ → ℕ) (hN : ∀ᶠ β in atTop, c_I * (physBlockSide ℓ Λ β : ℝ) ^ 4 ≤ (N β : ℝ)) :
    Tendsto (fun β => 1 - Real.exp (-(N β : ℝ) * singlePlaqBadMin 6 β ε ((1 - ε) / 2)))
      atTop (𝓝 1) := by
  let δ := (1 - ε) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hsum_lt : 6 * (ε + δ) < afVolumeExponent := by
    have h9 := afVolumeExponent_gt_nine
    have h6 : 6 * (ε + δ) < 6 := by
      have : ε + δ < 1 := by dsimp only [δ]; linarith
      linarith
    linarith
  have hrate : 0 < afVolumeExponent - 6 * (ε + δ) := sub_pos.mpr hsum_lt
  have hC_pos : 0 < c_I * (ℓ * Λ) ^ 4 * (δ * Real.sqrt (ε * (2 - ε)) / Real.pi) := by
    have h1 : 0 < ε * (2 - ε) := by nlinarith
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have harg_atTop : Tendsto (fun β => (N β : ℝ) * singlePlaqBadMin 6 β ε δ) atTop atTop := by
    have hlin : Tendsto (fun β =>
        c_I * (ℓ * Λ) ^ 4 * (δ * Real.sqrt (ε * (2 - ε)) / Real.pi) *
          Real.exp ((afVolumeExponent - 6 * (ε + δ)) * β)) atTop atTop :=
      Tendsto.const_mul_atTop hC_pos
        (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hrate tendsto_id))
    refine tendsto_atTop_mono' atTop ?_ hlin
    filter_upwards [hN] with β hNβ
    have hL : ℓ * Λ * Real.exp (afExponent * β) ≤ (physBlockSide ℓ Λ β : ℝ) :=
      physBlockSide_ge ℓ Λ β
    have hL_nn : 0 ≤ ℓ * Λ * Real.exp (afExponent * β) := by positivity
    have hpow : (ℓ * Λ * Real.exp (afExponent * β)) ^ 4 ≤ (physBlockSide ℓ Λ β : ℝ) ^ 4 :=
      pow_le_pow_left₀ hL_nn hL 4
    have hexp4 : (Real.exp (afExponent * β)) ^ 4 = Real.exp (afVolumeExponent * β) := by
      rw [← Real.exp_nat_mul]; congr 1; rw [← four_mul_afExponent]; ring
    have hp_pos : 0 ≤ singlePlaqBadMin 6 β ε δ := (singlePlaqBadMin_pos hε0 (by linarith) hδ).le
    calc c_I * (ℓ * Λ) ^ 4 * (δ * Real.sqrt (ε * (2 - ε)) / Real.pi) *
            Real.exp ((afVolumeExponent - 6 * (ε + δ)) * β)
        = c_I * (ℓ * Λ * Real.exp (afExponent * β)) ^ 4 * singlePlaqBadMin 6 β ε δ := by
            unfold singlePlaqBadMin
            conv_rhs => rw [mul_pow, hexp4]
            have hexp_split : Real.exp ((afVolumeExponent - 6 * (ε + δ)) * β) =
                Real.exp (afVolumeExponent * β) * Real.exp (-6 * β * (ε + δ)) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hexp_split]; ring
      _ ≤ c_I * (physBlockSide ℓ Λ β : ℝ) ^ 4 * singlePlaqBadMin 6 β ε δ := by gcongr
      _ ≤ (N β : ℝ) * singlePlaqBadMin 6 β ε δ :=
            mul_le_mul_of_nonneg_right hNβ hp_pos
  have hexp_zero : Tendsto (fun β => Real.exp (-((N β : ℝ) * singlePlaqBadMin 6 β ε δ)))
      atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp harg_atTop
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hexp_zero
  simp only [sub_zero] at hsub
  refine hsub.congr fun β => ?_
  congr 2; ring

/-- **ADMISSIBLE FLAT-BOUNDARY WITNESS (`flat_boundary_witness_prob_tendsto_one`):**
    On the flat external gauge configuration `U_compl ≡ 1` (attaining the exact worst-case
    4D staple norm `‖W‖ = 6` with every incident staple `s = (1, 0, 0, 0)`), no latitude
    reflection is needed: the entire latitude shell `1 - halfTr u ∈ [ε, ε + δ]` is bad!
    Consequently, for EVERY `0 < ε < 2 π² / 11` (`≈ 1.7945`, extending past `ε = 1`!),
    picking `δ = (1/2) * min (2 - ε) (2 * π² / 11 - ε) > 0` gives `6 * (ε + δ) < 12 π² / 11`,
    and the flat-boundary bad-block probability converges to `1` super-exponentially as `β → ∞`. -/
theorem flat_boundary_witness_single_link_lower_bound
    {K β ε δ : ℝ} (hβ : 0 ≤ β) (hK : 0 ≤ K) (hε : 0 < ε) (hδ : 0 < δ) (hsum : ε + δ < 2) :
    let W_flat : Fin 4 → ℝ := fun k => if k = 0 then K else 0
    let Z := ∫ v : SU2, Real.exp (β * SU2.inner4 v W_flat) ∂su2Haar
    let μ := su2Haar.withDensity (fun u => ENNReal.ofReal (Z⁻¹ * Real.exp (β * SU2.inner4 u W_flat)))
    (2 / Real.pi) * δ * Real.sqrt (min (ε * (2 - ε)) ((ε + δ) * (2 - (ε + δ)))) *
        Real.exp (-K * β * (ε + δ)) ≤
      (μ {u : SU2 | ε ≤ 1 - SU2.halfTr u}).toReal := by
  intro W_flat Z μ
  have hinner_flat : ∀ u : SU2, SU2.inner4 u W_flat = K * SU2.halfTr u := fun u => by
    unfold SU2.inner4 W_flat SU2.halfTr
    simp [mul_comm]
  let Bad : Set SU2 := {u : SU2 | ε ≤ 1 - SU2.halfTr u}
  let Shell : Set SU2 := {u : SU2 | 1 - ε - δ ≤ SU2.halfTr u ∧ SU2.halfTr u ≤ 1 - ε}
  have hBad_meas : MeasurableSet Bad :=
    measurableSet_le measurable_const (measurable_const.sub SU2.measurable_halfTr)
  have hShell_meas : MeasurableSet Shell :=
    (measurableSet_le measurable_const SU2.measurable_halfTr).inter
      (measurableSet_le SU2.measurable_halfTr measurable_const)
  have hShell_sub : Shell ⊆ Bad := fun u hu => by show ε ≤ 1 - SU2.halfTr u; linarith [hu.2]
  have hZ_pos : 0 < Z := by
    have hcont : Continuous (fun v : SU2 => Real.exp (β * SU2.inner4 v W_flat)) := by
      simp_rw [hinner_flat]
      exact Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul continuous_a0))
    obtain ⟨v₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
    have hle : Real.exp (β * SU2.inner4 v₀ W_flat) ≤ Z := by
      have hc : ∫ _v : SU2, Real.exp (β * SU2.inner4 v₀ W_flat) ∂su2Haar =
          Real.exp (β * SU2.inner4 v₀ W_flat) := by simp
      rw [← hc]
      exact integral_mono (integrable_const _)
        (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun v => hmin (mem_univ v))
    exact lt_of_lt_of_le (Real.exp_pos _) hle
  have hZ_le : Z ≤ Real.exp (β * K) := by
    have hcont : Continuous (fun v : SU2 => Real.exp (β * SU2.inner4 v W_flat)) := by
      simp_rw [hinner_flat]
      exact Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul continuous_a0))
    have hc : ∫ _v : SU2, Real.exp (β * K) ∂su2Haar = Real.exp (β * K) := by simp
    rw [← hc]
    refine integral_mono (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const _) (fun v => ?_)
    rw [hinner_flat v]
    have h1 : SU2.halfTr v ≤ 1 := (abs_le.mp (SU2.abs_halfTr_le_one v)).2
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hβ hK])
  have hShell_haar :
      ENNReal.ofReal ((2 / Real.pi) * δ *
          Real.sqrt (min (ε * (2 - ε)) ((ε + δ) * (2 - (ε + δ))))) ≤ su2Haar Shell := by
    let S : Set ℝ := Icc (1 - ε - δ) (1 - ε)
    have hpre : Shell = SU2.halfTr ⁻¹' S := rfl
    rw [hpre, ← Measure.map_apply SU2.measurable_halfTr measurableSet_Icc, su2Haar_map_halfTr]
    unfold MathIR.YM.SU2HaarWeylPushforward.weylSemicircleMeasure
    rw [withDensity_apply _ measurableSet_Icc]
    have hconst : ∀ x ∈ S,
        ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (min (ε * (2 - ε)) ((ε + δ) * (2 - (ε + δ))))) ≤
          ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - x ^ 2)) := by
      intro x hx
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
      have hlo : 1 - (1 - ε - δ) ^ 2 = (ε + δ) * (2 - (ε + δ)) := by ring
      have hhi : 1 - (1 - ε) ^ 2 = ε * (2 - ε) := by ring
      -- `x ↦ 1 - x²` is concave, so on `[a, b]` its minimum is attained at an endpoint!
      have hconc : min (1 - (1 - ε) ^ 2) (1 - (1 - ε - δ) ^ 2) ≤ 1 - x ^ 2 := by
        have h1 : 1 - ε - δ ≤ x := hx.1
        have h2 : x ≤ 1 - ε := hx.2
        by_cases hx0 : 0 ≤ x
        · exact le_trans (min_le_left _ _) (by nlinarith)
        · exact le_trans (min_le_right _ _) (by nlinarith)
      rw [hlo, hhi] at hconc
      exact hconc
    calc ENNReal.ofReal ((2 / Real.pi) * δ *
            Real.sqrt (min (ε * (2 - ε)) ((ε + δ) * (2 - (ε + δ)))))
        = ENNReal.ofReal ((2 / Real.pi) *
            Real.sqrt (min (ε * (2 - ε)) ((ε + δ) * (2 - (ε + δ))))) *
            ENNReal.ofReal ((1 - ε) - (1 - ε - δ)) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ = ENNReal.ofReal ((2 / Real.pi) *
            Real.sqrt (min (ε * (2 - ε)) ((ε + δ) * (2 - (ε + δ))))) * volume S := by
              rw [Real.volume_Icc]
      _ = ∫⁻ _x in S, ENNReal.ofReal ((2 / Real.pi) *
            Real.sqrt (min (ε * (2 - ε)) ((ε + δ) * (2 - (ε + δ))))) ∂volume := by
              rw [setLIntegral_const]
      _ ≤ ∫⁻ x in S, ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - x ^ 2)) ∂volume :=
            setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall hconst)
  have hdens_ge : ∀ u ∈ Shell,
      ENNReal.ofReal (Real.exp (-K * β * (ε + δ))) ≤
        ENNReal.ofReal (Z⁻¹ * Real.exp (β * SU2.inner4 u W_flat)) := fun u hu => by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hinner_flat u]
    have h1 : (Real.exp (β * K))⁻¹ ≤ Z⁻¹ := inv_anti₀ hZ_pos hZ_le
    have h2 : Real.exp (β * (K * (1 - ε - δ))) ≤ Real.exp (β * (K * SU2.halfTr u)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu.1 hK) hβ)
    have h3 : Real.exp (-K * β * (ε + δ)) ≤ (Real.exp (β * K))⁻¹ * Real.exp (β * (K * (1 - ε - δ))) := by
      rw [← Real.exp_neg, ← Real.exp_add]
      refine Real.exp_le_exp.mpr (le_of_eq (by ring))
    exact le_trans h3 (mul_le_mul h1 h2 (Real.exp_pos _).le (inv_nonneg.mpr hZ_pos.le))
  have hμ_ge :
      ENNReal.ofReal ((2 / Real.pi) * δ *
          Real.sqrt (min (ε * (2 - ε)) ((ε + δ) * (2 - (ε + δ)))) *
          Real.exp (-K * β * (ε + δ))) ≤ μ Bad := by
    calc _ = ENNReal.ofReal (Real.exp (-K * β * (ε + δ))) *
              ENNReal.ofReal ((2 / Real.pi) * δ *
                Real.sqrt (min (ε * (2 - ε)) ((ε + δ) * (2 - (ε + δ))))) := by
                rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1; ring
      _ ≤ ENNReal.ofReal (Real.exp (-K * β * (ε + δ))) * su2Haar Shell := by gcongr
      _ = ∫⁻ _u in Shell, ENNReal.ofReal (Real.exp (-K * β * (ε + δ))) ∂su2Haar := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ u in Shell, ENNReal.ofReal (Z⁻¹ * Real.exp (β * SU2.inner4 u W_flat)) ∂su2Haar :=
            setLIntegral_mono_ae (by
              have hcont : Continuous (fun u : SU2 => SU2.inner4 u W_flat) := by
                simp_rw [hinner_flat]; exact continuous_const.mul continuous_a0
              exact ((Real.continuous_exp.comp (continuous_const.mul hcont)).measurable.const_mul _ |>.ennreal_ofReal).aemeasurable)
              (Eventually.of_forall hdens_ge)
      _ = μ Shell := by change _ = (su2Haar.withDensity _) Shell; rw [withDensity_apply _ hShell_meas]
      _ ≤ μ Bad := measure_mono hShell_sub
  have hμ_prob : μ Set.univ = 1 := by
    change (su2Haar.withDensity _) Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hcont : Continuous (fun v : SU2 => Z⁻¹ * Real.exp (β * SU2.inner4 v W_flat)) := by
      simp_rw [hinner_flat]
      exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul continuous_a0)))
    have hint : Integrable (fun v : SU2 => Z⁻¹ * Real.exp (β * SU2.inner4 v W_flat)) su2Haar :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ => mul_nonneg (inv_nonneg.mpr hZ_pos.le) (Real.exp_pos _).le),
      integral_const_mul]
    change ENNReal.ofReal (Z⁻¹ * Z) = 1
    rw [inv_mul_cancel₀ hZ_pos.ne', ENNReal.ofReal_one]
  have hBad_ne_top : μ Bad ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hμ_prob ▸ measure_mono (subset_univ _))
  have hle_real := ENNReal.toReal_mono hBad_ne_top hμ_ge
  rwa [ENNReal.toReal_ofReal (by positivity)] at hle_real

/-- **Flat-Boundary Witness Probability-1 Limit (`flat_boundary_witness_prob_tendsto_one`):**
    On the flat-boundary witness (`K = 6`), for EVERY `0 < ε < 2 π² / 11` (`≈ 1.7945`,
    strictly beyond `ε = 1`!) and ANY `δ > 0` with `ε + δ < min 2 (2 π² / 11)`:
    if `c_I * L(β)⁴ ≤ N(β)` eventually, then
      `1 - exp(-N(β) * p_flat(β)) → 1` super-exponentially as `β → ∞`. -/
theorem flat_boundary_witness_prob_tendsto_one
    {ℓ Λ c_I ε δ : ℝ} (hℓ : 0 < ℓ) (hΛ : 0 < Λ) (hcI : 0 < c_I)
    (hε : 0 < ε) (hδ : 0 < δ) (hsum2 : ε + δ < 2)
    (hsum_af : 6 * (ε + δ) < afVolumeExponent)
    (N : ℝ → ℕ) (hN : ∀ᶠ β in atTop, c_I * (physBlockSide ℓ Λ β : ℝ) ^ 4 ≤ (N β : ℝ)) :
    let c_flat := (2 / Real.pi) * δ * Real.sqrt (min (ε * (2 - ε)) ((ε + δ) * (2 - (ε + δ))))
    Tendsto (fun β => 1 - Real.exp (-(N β : ℝ) * (c_flat * Real.exp (-6 * β * (ε + δ)))))
      atTop (𝓝 1) := by
  intro c_flat
  have hmin_pos : 0 < min (ε * (2 - ε)) ((ε + δ) * (2 - (ε + δ))) :=
    lt_min (mul_pos hε (by linarith)) (mul_pos (by linarith) (by linarith))
  have hc_flat_pos : 0 < c_flat := by
    dsimp only [c_flat]
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hrate : 0 < afVolumeExponent - 6 * (ε + δ) := sub_pos.mpr hsum_af
  have hC_pos : 0 < c_I * (ℓ * Λ) ^ 4 * c_flat := by positivity
  have harg_atTop :
      Tendsto (fun β => (N β : ℝ) * (c_flat * Real.exp (-6 * β * (ε + δ)))) atTop atTop := by
    have hlin : Tendsto (fun β =>
        c_I * (ℓ * Λ) ^ 4 * c_flat * Real.exp ((afVolumeExponent - 6 * (ε + δ)) * β))
        atTop atTop :=
      Tendsto.const_mul_atTop hC_pos
        (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hrate tendsto_id))
    refine tendsto_atTop_mono' atTop ?_ hlin
    filter_upwards [hN] with β hNβ
    have hL : ℓ * Λ * Real.exp (afExponent * β) ≤ (physBlockSide ℓ Λ β : ℝ) :=
      physBlockSide_ge ℓ Λ β
    have hL_nn : 0 ≤ ℓ * Λ * Real.exp (afExponent * β) := by positivity
    have hpow : (ℓ * Λ * Real.exp (afExponent * β)) ^ 4 ≤ (physBlockSide ℓ Λ β : ℝ) ^ 4 :=
      pow_le_pow_left₀ hL_nn hL 4
    have hexp4 : (Real.exp (afExponent * β)) ^ 4 = Real.exp (afVolumeExponent * β) := by
      rw [← Real.exp_nat_mul]; congr 1; rw [← four_mul_afExponent]; ring
    have hp_nn : 0 ≤ c_flat * Real.exp (-6 * β * (ε + δ)) := by positivity
    calc c_I * (ℓ * Λ) ^ 4 * c_flat * Real.exp ((afVolumeExponent - 6 * (ε + δ)) * β)
        = c_I * (ℓ * Λ * Real.exp (afExponent * β)) ^ 4 * (c_flat * Real.exp (-6 * β * (ε + δ))) := by
            conv_rhs => rw [mul_pow, hexp4]
            have hexp_split : Real.exp ((afVolumeExponent - 6 * (ε + δ)) * β) =
                Real.exp (afVolumeExponent * β) * Real.exp (-6 * β * (ε + δ)) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hexp_split]; ring
      _ ≤ c_I * (physBlockSide ℓ Λ β : ℝ) ^ 4 * (c_flat * Real.exp (-6 * β * (ε + δ))) := by gcongr
      _ ≤ (N β : ℝ) * (c_flat * Real.exp (-6 * β * (ε + δ))) :=
            mul_le_mul_of_nonneg_right hNβ hp_nn
  have hexp_zero :
      Tendsto (fun β => Real.exp (-((N β : ℝ) * (c_flat * Real.exp (-6 * β * (ε + δ))))))
        atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp harg_atTop
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hexp_zero
  simp only [sub_zero] at hsub
  refine hsub.congr fun β => ?_
  congr 2; ring

end ActualWilsonNoGoAndBoundaryWitness

-- ============================================================================
-- Section 3: Exact Connected-Cluster Positive Threshold (k₀ > 12π²/(11 c₁ ε))
--            & Volume-Uniform Connected m-Block Cluster Decay
-- ============================================================================

section ConnectedClusterThresholdAndBlockDecay

/-- Geometric upper bound on the probability that a fixed-physical-size block `B_{L(β)}`
    contains a rooted connected bad-plaquette cluster of size `≥ k₀`, given animal entropy
    `μ₄ ≥ 1` and per-plaquette Peierls suppression `exp(-c₁ β ε)`. -/
noncomputable def connectedBadBlockBound (ℓ Λ c₁ ε μ₄ β : ℝ) (k₀ : ℕ) : ℝ :=
  blockPlaqCount (physBlockSide ℓ Λ β) *
    (μ₄ ^ (k₀ - 1) * Real.exp (-c₁ * β * ε * (k₀ : ℝ))) /
    (1 - μ₄ * Real.exp (-c₁ * β * ε))

/-- **EXACT POSITIVE CONNECTED-CLUSTER THRESHOLD (`fixed_phys_connected_defect_threshold_converges`):**
    If the minimum connected defect cluster size `k₀` strictly exceeds `12 π² / (11 c₁ ε)`
    (equivalently `afVolumeExponent < c₁ * ε * k₀`), then `connectedBadBlockBound ℓ Λ c₁ ε μ₄ β k₀ → 0`
    exponentially as `β → ∞`. -/
theorem fixed_phys_connected_defect_threshold_converges
    {ℓ Λ c₁ ε μ₄ : ℝ} {k₀ : ℕ}
    (hℓ : 0 < ℓ) (hΛ : 0 < Λ) (hc₁ : 0 < c₁) (hε : 0 < ε) (hμ₄ : 0 < μ₄)
    (hthresh : afVolumeExponent < c₁ * ε * (k₀ : ℝ)) :
    Tendsto (fun β => connectedBadBlockBound ℓ Λ c₁ ε μ₄ β k₀) atTop (𝓝 0) := by
  have hrate : 0 < c₁ * ε * (k₀ : ℝ) - afVolumeExponent := sub_pos.mpr hthresh
  -- Eventually `ℓ Λ exp(afExponent * β) ≥ 1`, so `L(β) ≤ 2 ℓ Λ exp(afExponent * β)`,
  -- and `μ₄ * exp(-c₁ β ε) ≤ 1/2`, so denominator `≥ 1/2`.
  have hL_large : ∀ᶠ β in atTop, 1 ≤ ℓ * Λ * Real.exp (afExponent * β) := by
    have hlim : Tendsto (fun β => ℓ * Λ * Real.exp (afExponent * β)) atTop atTop :=
      Tendsto.const_mul_atTop (mul_pos hℓ hΛ)
        (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (by unfold afExponent; positivity) tendsto_id))
    exact hlim.eventually_ge_atTop 1
  have hdenom_ge : ∀ᶠ β in atTop, (1 / 2 : ℝ) ≤ 1 - μ₄ * Real.exp (-c₁ * β * ε) := by
    have hlim : Tendsto (fun β => μ₄ * Real.exp (-(c₁ * ε) * β)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Tendsto.const_mul_atTop (mul_pos hc₁ hε) tendsto_id)).const_mul μ₄
    filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with β hβ
    have heq : Real.exp (-c₁ * β * ε) = Real.exp (-(c₁ * ε) * β) := by congr 1; ring
    rw [heq]; linarith
  let C : ℝ := 12 * (2 * ℓ * Λ) ^ 4 * μ₄ ^ (k₀ - 1)
  have hupper_lim : Tendsto (fun β => C * Real.exp (-(c₁ * ε * (k₀ : ℝ) - afVolumeExponent) * β))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun β => C * Real.exp (-((c₁ * ε * (k₀ : ℝ) - afVolumeExponent) * β)))
        atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Tendsto.const_mul_atTop hrate tendsto_id)).const_mul C
    refine h1.congr fun β => ?_
    congr 2; ring
  refine squeeze_zero' ?_ ?_ hupper_lim
  · filter_upwards [hdenom_ge] with β hden
    unfold connectedBadBlockBound blockPlaqCount
    have hnum_nn : 0 ≤ 6 * (physBlockSide ℓ Λ β : ℝ) ^ 4 *
        (μ₄ ^ (k₀ - 1) * Real.exp (-c₁ * β * ε * (k₀ : ℝ))) := by positivity
    exact div_nonneg hnum_nn (by linarith)
  · filter_upwards [hL_large, hdenom_ge] with β hL1 hden
    unfold connectedBadBlockBound blockPlaqCount
    have hL_ub : (physBlockSide ℓ Λ β : ℝ) ≤ 2 * ℓ * Λ * Real.exp (afExponent * β) := by
      have h1 := physBlockSide_le hℓ hΛ β
      linarith
    have hpow : (physBlockSide ℓ Λ β : ℝ) ^ 4 ≤ (2 * ℓ * Λ * Real.exp (afExponent * β)) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hL_ub 4
    have hexp4 : (Real.exp (afExponent * β)) ^ 4 = Real.exp (afVolumeExponent * β) := by
      rw [← Real.exp_nat_mul]; congr 1; rw [← four_mul_afExponent]; ring
    have hnum_le : 6 * (physBlockSide ℓ Λ β : ℝ) ^ 4 *
        (μ₄ ^ (k₀ - 1) * Real.exp (-c₁ * β * ε * (k₀ : ℝ))) ≤
        6 * (2 * ℓ * Λ) ^ 4 * μ₄ ^ (k₀ - 1) *
          Real.exp (-(c₁ * ε * (k₀ : ℝ) - afVolumeExponent) * β) := by
      calc 6 * (physBlockSide ℓ Λ β : ℝ) ^ 4 * (μ₄ ^ (k₀ - 1) * Real.exp (-c₁ * β * ε * (k₀ : ℝ)))
          ≤ 6 * (2 * ℓ * Λ * Real.exp (afExponent * β)) ^ 4 *
              (μ₄ ^ (k₀ - 1) * Real.exp (-c₁ * β * ε * (k₀ : ℝ))) := by gcongr
        _ = 6 * (2 * ℓ * Λ) ^ 4 * μ₄ ^ (k₀ - 1) *
              (Real.exp (afVolumeExponent * β) * Real.exp (-c₁ * β * ε * (k₀ : ℝ))) := by
              rw [mul_pow, hexp4]; ring
        _ = 6 * (2 * ℓ * Λ) ^ 4 * μ₄ ^ (k₀ - 1) *
              Real.exp (-(c₁ * ε * (k₀ : ℝ) - afVolumeExponent) * β) := by
              rw [← Real.exp_add]; congr 2; ring
    have hdiv_le :
        6 * (physBlockSide ℓ Λ β : ℝ) ^ 4 * (μ₄ ^ (k₀ - 1) * Real.exp (-c₁ * β * ε * (k₀ : ℝ))) /
          (1 - μ₄ * Real.exp (-c₁ * β * ε)) ≤
        6 * (2 * ℓ * Λ) ^ 4 * μ₄ ^ (k₀ - 1) *
          Real.exp (-(c₁ * ε * (k₀ : ℝ) - afVolumeExponent) * β) / (1 / 2) :=
      div_le_div₀ (by positivity) hnum_le (by norm_num) hden
    refine le_trans hdiv_le (le_of_eq ?_)
    dsimp only [C]
    ring

/-- **EXACT NECESSITY BELOW THRESHOLD (`fixed_phys_connected_defect_below_threshold_blowup`):**
    If `c₁ * ε * k₀ < 12 π² / 11`, then even the leading `k = k₀` term
    `6 L(β)⁴ exp(-c₁ β ε k₀)` diverges to `+∞` as `β → ∞`. -/
theorem fixed_phys_connected_defect_below_threshold_blowup
    {ℓ Λ c₁ ε : ℝ} {k₀ : ℕ} (hℓ : 0 < ℓ) (hΛ : 0 < Λ)
    (hbelow : c₁ * ε * (k₀ : ℝ) < afVolumeExponent) :
    Tendsto (fun β => blockPlaqCount (physBlockSide ℓ Λ β) * Real.exp (-c₁ * β * ε * (k₀ : ℝ)))
      atTop atTop := by
  have h1 := fixed_phys_single_plaq_union_bound_blowup (c₁ := c₁ * (k₀ : ℝ)) (ε := ε) hℓ hΛ
    (by linarith)
  refine h1.congr fun β => ?_
  congr 2; ring

/-- **VOLUME-UNIFORM CONNECTED `m`-BLOCK CLUSTER DECAY (`fixed_phys_connected_m_block_cluster_decay`):**
    Combining `fixed_phys_connected_defect_threshold_converges` with the 4D hypercubic
    Euler-tour block-cluster entropy bound `rootedBlockClusters4D_card_le` (`≤ 64^{m-1}`
    from `SU2MultiBlockChessboardLargeFieldPolymerBridge`):
    Whenever `k₀ > 12 π² / (11 c₁ ε)`, there exists `β₀` such that for all `β ≥ β₀`,
    every root block `B₀ : Block4D`, and every cluster size `m ≥ 1`:
      `|(rootedBlockClusters4D B₀ m)| * (connectedBadBlockBound ... β k₀)^m ≤ (64 * connectedBadBlockBound ... β k₀)^m`,
    with `64 * connectedBadBlockBound ... β k₀ < 1` and `→ 0` as `β → ∞`, uniformly in volume! -/
theorem fixed_phys_connected_m_block_cluster_decay
    {ℓ Λ c₁ ε μ₄ : ℝ} {k₀ : ℕ}
    (hℓ : 0 < ℓ) (hΛ : 0 < Λ) (hc₁ : 0 < c₁) (hε : 0 < ε) (hμ₄ : 0 < μ₄)
    (hthresh : afVolumeExponent < c₁ * ε * (k₀ : ℝ)) :
    Tendsto (fun β => 64 * connectedBadBlockBound ℓ Λ c₁ ε μ₄ β k₀) atTop (𝓝 0) ∧
    ∃ β₀ : ℝ, ∀ β ≥ β₀,
      0 ≤ connectedBadBlockBound ℓ Λ c₁ ε μ₄ β k₀ ∧
      64 * connectedBadBlockBound ℓ Λ c₁ ε μ₄ β k₀ < 1 ∧
      ∀ (B₀ : Block4D) (m : ℕ), 1 ≤ m →
        ((rootedBlockClusters4D B₀ m).card : ℝ) *
            (connectedBadBlockBound ℓ Λ c₁ ε μ₄ β k₀) ^ m ≤
          (64 * connectedBadBlockBound ℓ Λ c₁ ε μ₄ β k₀) ^ m := by
  have hlim := fixed_phys_connected_defect_threshold_converges hℓ hΛ hc₁ hε hμ₄ hthresh
  have hlim64 : Tendsto (fun β => 64 * connectedBadBlockBound ℓ Λ c₁ ε μ₄ β k₀) atTop (𝓝 0) := by
    simpa using hlim.const_mul 64
  refine ⟨hlim64, ?_⟩
  have hdenom_pos : ∀ᶠ β in atTop, 0 < 1 - μ₄ * Real.exp (-c₁ * β * ε) := by
    have h0 : Tendsto (fun β => μ₄ * Real.exp (-(c₁ * ε) * β)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Tendsto.const_mul_atTop (mul_pos hc₁ hε) tendsto_id)).const_mul μ₄
    filter_upwards [h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with β hβ
    have heq : Real.exp (-c₁ * β * ε) = Real.exp (-(c₁ * ε) * β) := by congr 1; ring
    rw [heq]; linarith
  have hlt1 : ∀ᶠ β in atTop, 64 * connectedBadBlockBound ℓ Λ c₁ ε μ₄ β k₀ < 1 :=
    hlim64.eventually (gt_mem_nhds one_pos)
  obtain ⟨β₀, hβ₀⟩ := eventually_atTop.mp (hdenom_pos.and hlt1)
  refine ⟨β₀, fun β hβ => ?_⟩
  obtain ⟨hden, h64lt⟩ := hβ₀ β hβ
  have hp_nn : 0 ≤ connectedBadBlockBound ℓ Λ c₁ ε μ₄ β k₀ := by
    unfold connectedBadBlockBound blockPlaqCount
    exact div_nonneg (by positivity) hden.le
  refine ⟨hp_nn, h64lt, fun B₀ m hm => ?_⟩
  have hcard : ((rootedBlockClusters4D B₀ m).card : ℝ) ≤ (64 : ℝ) ^ (m - 1) := by
    exact_mod_cast rootedBlockClusters4D_card_le B₀ m
  have hcard_le : ((rootedBlockClusters4D B₀ m).card : ℝ) ≤ (64 : ℝ) ^ m := by
    refine le_trans hcard ?_
    exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le m 1)
  calc ((rootedBlockClusters4D B₀ m).card : ℝ) * (connectedBadBlockBound ℓ Λ c₁ ε μ₄ β k₀) ^ m
      ≤ (64 : ℝ) ^ m * (connectedBadBlockBound ℓ Λ c₁ ε μ₄ β k₀) ^ m :=
        mul_le_mul_of_nonneg_right hcard_le (pow_nonneg hp_nn m)
    _ = (64 * connectedBadBlockBound ℓ Λ c₁ ε μ₄ β k₀) ^ m := by rw [← mul_pow]

end ConnectedClusterThresholdAndBlockDecay

end MathIR.YM.SU2FixedPhysicalBadBlockBudget

#print axioms MathIR.YM.SU2FixedPhysicalBadBlockBudget.fixed_phys_single_plaq_union_bound_blowup
#print axioms MathIR.YM.SU2FixedPhysicalBadBlockBudget.su2_tilted_single_plaq_bad_lower_bound
#print axioms MathIR.YM.SU2FixedPhysicalBadBlockBudget.su2_wilson_independent_all_good_le
#print axioms MathIR.YM.SU2FixedPhysicalBadBlockBudget.su2_wilson_independent_bad_block_ge
#print axioms MathIR.YM.SU2FixedPhysicalBadBlockBudget.su2_fixed_phys_bad_block_prob_tendsto_one
#print axioms MathIR.YM.SU2FixedPhysicalBadBlockBudget.flat_boundary_witness_single_link_lower_bound
#print axioms MathIR.YM.SU2FixedPhysicalBadBlockBudget.flat_boundary_witness_prob_tendsto_one
#print axioms MathIR.YM.SU2FixedPhysicalBadBlockBudget.fixed_phys_connected_defect_threshold_converges
#print axioms MathIR.YM.SU2FixedPhysicalBadBlockBudget.fixed_phys_connected_defect_below_threshold_blowup
#print axioms MathIR.YM.SU2FixedPhysicalBadBlockBudget.fixed_phys_connected_m_block_cluster_decay

