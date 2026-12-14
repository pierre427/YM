/-
  MathIR/YM/SU2GlobalGoodSuperpolyKilledObstructionBridge.lean

  Exported Double-Exponential / `o(a^p)` Global Good-Event Collapse,
  Stationary Killed-Chain Indicator Obstruction (`λ_B = o(a^p)`), and
  Localized Exterior-Measurable Wilson Event Interface

  Status: kernel-checked exploratory_research module
  (`2026-12-02`; `leanprover/lean4:v4.32.0`, targeted Mathlib imports only, zero `sorry`, zero
  `admit`, zero `axiom`, zero `native_decide`, zero warnings, standard axioms
  `[propext, Classical.choice, Quot.sound]`).

  Mathematical content (dispatch item `seq 3841`, building on
  `SU2GlobalGoodGapPlaneFactorizationBridge` without duplicating `agy-ym-canonical-chain`'s
  symmetrized path-shift operator `K`):
  1. **Exported pointwise double-exponential upper bound:**
     For every fixed physical side `ℓ > 0`, scale `Λ > 0`, defect threshold `0 < ε < π² / 11`,
     shift class `s : ShiftClass`, and finite cutoff `(L, B, m, β, E)` with `B ≥ 4`, `m ≥ 1`,
     `L = 2 * m * B ≥ ℓ / afSpacing Λ β`, `β ≥ 0`, we export the explicit `(L, β, E)`-uniform
     positive constants `gapPlaneExpPrefactor ℓ Λ ε > 0` and `gapPlaneExpRate ε > 0` such that:
       `(groundStateMeasure E).real (wilsonGoodSlice L B m ε s) ≤ exp(-c₀ * exp(γ * β))`
     and identically for `(threeSliceLaw E).real (wilsonGoodExterior L B m ε s)`.
  2. **Super-polynomial collapse relative to every power of `a = afSpacing Λ β`:**
     For EVERY fixed real exponent `p : ℝ` (including `p = 1` for `a`, `p = 2` for `a²`, etc.),
       `(groundStateMeasure (E k)).real (wilsonGoodSlice ...) / (afSpacing Λ (β k)) ^ p → 0`
     and identically for `(threeSliceLaw (E k)).real (wilsonGoodExterior ...) / (afSpacing Λ (β k)) ^ p`.
  3. **Killed-chain stationary indicator obstruction (`KilledIndicatorUpperBound`):**
     For any sequence `lam_B k` obeying the stationary indicator upper bound
     `lam_B k ≤ π_G k / π_B k` (`π_G k + π_B k = 1`, `0 < π_B k`) on the global complement
     `B_s = (wilsonGoodSlice L B m ε s)ᶜ` (or `(wilsonGoodExterior L B m ε s)ᶜ`), we prove:
     - `lam_B k / (afSpacing Λ (β k)) ^ p → 0` for every fixed `p : ℝ`, and
     - `¬ ∃ c > 0, ∀ᶠ k, c * (afSpacing Λ (β k)) ^ p ≤ lam_B k`
       (in particular ruling out any `O(a)` lower bound `λ_B ≥ c · a` on the global `B_s`).
  4. **Localized Wilson exterior event interface (preserving `exteriorSigma` & center geometry):**
     For any subset `Q : Set (spatialTorus3D L).Plaq` of exterior plaquettes, we define
     `wilsonPlaqSetGoodSlice L Q ε` / `wilsonPlaqSetGoodExterior L Q ε`, prove exact
     `MeasurableSet[exteriorSigma L B m s]` and `wilsonGoodExterior ⊆ wilsonPlaqSetGoodExterior`,
     and instantiate a concrete block-localized collar `localBoxExteriorPlaqs L B m s j r` whose
     cardinality is bounded by `3 * (2 * B + 2 * r) ^ 3` — independent of the number of blocks `m`
     and global torus side `L`, avoiding the global `L² / 2` gap-plane collapse mechanism while
     leaving the 4D-to-3-slice probability transfer explicitly open until justified.
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathIR.YM.SU2GlobalGoodGapPlaneFactorizationBridge

open scoped BigOperators NNReal ENNReal
open MeasureTheory Filter Topology
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.BridgeOneColorFactorization
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2VacuumOverlappingBlockComparison
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.SU2ThreeSliceBadExteriorVariance
open MathIR.YM.SU2WilsonBadExteriorEscape
open MathIR.YM.SU2FixedPhysicalBadBlockBudget
open MathIR.YM.SU2GlobalGoodGapPlaneFactorization

namespace MathIR.YM.SU2GlobalGoodSuperpolyKilledObstruction

-- ============================================================================
-- Section 1: Exported Pointwise Double-Exponential Upper Bound
-- ============================================================================

section PointwiseDoubleExp

/-- Canonical slack-splitting parameters `(ε', δ)` for `0 < ε < π² / 11`:
`ε' = ε + (π²/11 - ε)/3`, `δ = (π²/11 - ε)/3`. -/
noncomputable def gapPlaneEpsPrime (ε : ℝ) : ℝ :=
  ε + (Real.pi ^ 2 / 11 - ε) / 3

noncomputable def gapPlaneDelta (ε : ℝ) : ℝ :=
  (Real.pi ^ 2 / 11 - ε) / 3

/-- Explicit positive double-exponential growth rate `γ(ε) = 2 * afExponent - 6 * (ε' + δ) > 0`
for any `0 < ε < π² / 11` (independent of `ℓ, Λ, L, B, m, β, E`). -/
noncomputable def gapPlaneExpRate (ε : ℝ) : ℝ :=
  2 * afExponent - 6 * (gapPlaneEpsPrime ε + gapPlaneDelta ε)

/-- Explicit positive prefactor `c₀(ℓ, Λ, ε) = (ℓ * Λ)² / 2 * (δ * √(ε' * (2 - ε')) / π) > 0`
for any `ℓ > 0`, `Λ > 0`, `0 < ε < π² / 11` (independent of `L, B, m, β, E`). -/
noncomputable def gapPlaneExpPrefactor (ℓ Λ ε : ℝ) : ℝ :=
  (ℓ * Λ) ^ 2 / 2 *
    (gapPlaneDelta ε * Real.sqrt (gapPlaneEpsPrime ε * (2 - gapPlaneEpsPrime ε)) / Real.pi)

lemma gapPlaneExpRate_pos {ε : ℝ} (hε_lt : ε < Real.pi ^ 2 / 11) :
    0 < gapPlaneExpRate ε := by
  unfold gapPlaneExpRate gapPlaneEpsPrime gapPlaneDelta afExponent
  linarith

lemma gapPlaneExpPrefactor_pos {ℓ Λ ε : ℝ} (hℓ : 0 < ℓ) (hΛ : 0 < Λ)
    (hε0 : 0 < ε) (hε_lt : ε < Real.pi ^ 2 / 11) :
    0 < gapPlaneExpPrefactor ℓ Λ ε := by
  have hpi1 : Real.pi ^ 2 / 11 < 1 := pi_sq_div_eleven_lt_one
  have hε'0 : 0 < gapPlaneEpsPrime ε := by unfold gapPlaneEpsPrime; linarith
  have hε'1 : gapPlaneEpsPrime ε < 1 := by unfold gapPlaneEpsPrime; linarith
  have hδ0 : 0 < gapPlaneDelta ε := by unfold gapPlaneDelta; linarith
  have hsq : 0 < gapPlaneEpsPrime ε * (2 - gapPlaneEpsPrime ε) := by nlinarith
  have hpi : 0 < Real.pi := Real.pi_pos
  unfold gapPlaneExpPrefactor
  positivity

/-- **Exported Pointwise Double-Exponential Bound (`groundStateMeasure E`):**
For EVERY fixed `ℓ > 0`, `Λ > 0`, `0 < ε < π² / 11`, shift class `s`, and finite cutoff
`(L, B, m, β, E)` with `B ≥ 4`, `m ≥ 1`, `L = 2 * m * B ≥ ℓ / afSpacing Λ β`, `0 ≤ β`:
  `(groundStateMeasure E).real (wilsonGoodSlice L B m ε s)`
    `≤ Real.exp (-(gapPlaneExpPrefactor ℓ Λ ε * Real.exp (gapPlaneExpRate ε * β)))`. -/
theorem wilsonGoodSlice_le_double_exp_pointwise
    {ℓ Λ ε : ℝ} (hℓ : 0 < ℓ) (hΛ : 0 < Λ) (hε0 : 0 < ε) (hε_lt : ε < Real.pi ^ 2 / 11)
    (s : ShiftClass)
    {L B m : ℕ} [NeZero L] (hB : 4 ≤ B) (hm : 1 ≤ m) (hL : L = 2 * m * B)
    {β : ℝ} (hβ0 : 0 ≤ β) (hL_phys : ℓ / afSpacing Λ β ≤ (L : ℝ))
    (E : PrincipalEigenpair (spatialTorus3D L) β) :
    (groundStateMeasure E).real (wilsonGoodSlice L B m ε s) ≤
      Real.exp (-(gapPlaneExpPrefactor ℓ Λ ε * Real.exp (gapPlaneExpRate ε * β))) := by
  have hε_lt' : ε < gapPlaneEpsPrime ε := by unfold gapPlaneEpsPrime; linarith
  have hε'0 : 0 < gapPlaneEpsPrime ε := by unfold gapPlaneEpsPrime; linarith
  have hδ0 : 0 < gapPlaneDelta ε := by unfold gapPlaneDelta; linarith
  have hsum_lt : gapPlaneEpsPrime ε + gapPlaneDelta ε < Real.pi ^ 2 / 11 := by
    unfold gapPlaneEpsPrime gapPlaneDelta; linarith
  have hsum1 : gapPlaneEpsPrime ε + gapPlaneDelta ε ≤ 1 :=
    (hsum_lt.trans pi_sq_div_eleven_lt_one).le
  have hmain := (groundStateMeasure_wilsonGoodSlice_le_exp
    hB hm hL s hβ0 E hε_lt' hε'0 hδ0 hsum1).2
  have hL2 : ((L * (m * B) : ℕ) : ℝ) = ((L : ℝ) ^ 2) / 2 := by
    have hnat : 2 * (L * (m * B)) = L * L := by rw [hL]; ring
    have hcast : (2 : ℝ) * ((L * (m * B) : ℕ) : ℝ) = (L : ℝ) ^ 2 := by
      have := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast at this ⊢
      linarith
    linarith
  have hL_lb : ℓ * Λ * Real.exp (afExponent * β) ≤ (L : ℝ) := by
    have h1 := hL_phys
    rw [afSpacing_eq, div_eq_mul_inv, mul_inv, inv_inv, neg_mul, Real.exp_neg, inv_inv] at h1
    linarith
  have hLsq_lb : (ℓ * Λ) ^ 2 / 2 * Real.exp (2 * afExponent * β) ≤
      ((L * (m * B) : ℕ) : ℝ) := by
    rw [hL2]
    have hsq := sq_le_sq'
      (by linarith [mul_nonneg (mul_nonneg hℓ.le hΛ.le) (Real.exp_pos (afExponent * β)).le]) hL_lb
    have hexp2 : (ℓ * Λ * Real.exp (afExponent * β)) ^ 2 =
        (ℓ * Λ) ^ 2 * Real.exp (2 * afExponent * β) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 1; congr 1; push_cast; ring
    rw [hexp2] at hsq
    linarith
  have hprod_lb : gapPlaneExpPrefactor ℓ Λ ε * Real.exp (gapPlaneExpRate ε * β) ≤
      ((L * (m * B) : ℕ) : ℝ) * singlePlaqBadMin 6 β (gapPlaneEpsPrime ε) (gapPlaneDelta ε) := by
    have h1 := mul_le_mul_of_nonneg_right hLsq_lb
      (singlePlaqBadMin_pos (K := 6) (β := β) hε'0 (by linarith) hδ0).le
    unfold singlePlaqBadMin at h1 ⊢
    have hmerge : (ℓ * Λ) ^ 2 / 2 * Real.exp (2 * afExponent * β) *
          (gapPlaneDelta ε * Real.sqrt (gapPlaneEpsPrime ε * (2 - gapPlaneEpsPrime ε)) / Real.pi *
            Real.exp (-6 * β * (gapPlaneEpsPrime ε + gapPlaneDelta ε))) =
        gapPlaneExpPrefactor ℓ Λ ε * Real.exp (gapPlaneExpRate ε * β) := by
      unfold gapPlaneExpPrefactor gapPlaneExpRate
      have hexp : Real.exp (2 * afExponent * β) *
            Real.exp (-6 * β * (gapPlaneEpsPrime ε + gapPlaneDelta ε)) =
          Real.exp ((2 * afExponent - 6 * (gapPlaneEpsPrime ε + gapPlaneDelta ε)) * β) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (ℓ * Λ) ^ 2 / 2 * Real.exp (2 * afExponent * β) *
            (gapPlaneDelta ε * Real.sqrt (gapPlaneEpsPrime ε * (2 - gapPlaneEpsPrime ε)) / Real.pi *
              Real.exp (-6 * β * (gapPlaneEpsPrime ε + gapPlaneDelta ε)))
          = ((ℓ * Λ) ^ 2 / 2 *
              (gapPlaneDelta ε * Real.sqrt (gapPlaneEpsPrime ε * (2 - gapPlaneEpsPrime ε)) / Real.pi)) *
            (Real.exp (2 * afExponent * β) *
              Real.exp (-6 * β * (gapPlaneEpsPrime ε + gapPlaneDelta ε))) := by ring
        _ = ((ℓ * Λ) ^ 2 / 2 *
              (gapPlaneDelta ε * Real.sqrt (gapPlaneEpsPrime ε * (2 - gapPlaneEpsPrime ε)) / Real.pi)) *
            Real.exp ((2 * afExponent - 6 * (gapPlaneEpsPrime ε + gapPlaneDelta ε)) * β) := by
            rw [hexp]
    linarith
  exact hmain.trans (Real.exp_le_exp.mpr (by linarith))

/-- Identical exported pointwise double-exponential bound for
`(threeSliceLaw E).real (wilsonGoodExterior L B m ε s)`. -/
theorem threeSliceLaw_wilsonGoodExterior_le_double_exp_pointwise
    {ℓ Λ ε : ℝ} (hℓ : 0 < ℓ) (hΛ : 0 < Λ) (hε0 : 0 < ε) (hε_lt : ε < Real.pi ^ 2 / 11)
    (s : ShiftClass)
    {L B m : ℕ} [NeZero L] (hB : 4 ≤ B) (hm : 1 ≤ m) (hL : L = 2 * m * B)
    {β : ℝ} (hβ0 : 0 ≤ β) (hL_phys : ℓ / afSpacing Λ β ≤ (L : ℝ))
    (E : PrincipalEigenpair (spatialTorus3D L) β) :
    (threeSliceLaw E).real (wilsonGoodExterior L B m ε s) ≤
      Real.exp (-(gapPlaneExpPrefactor ℓ Λ ε * Real.exp (gapPlaneExpRate ε * β))) := by
  have heq : (threeSliceLaw E).real (wilsonGoodExterior L B m ε s) =
      (groundStateMeasure E).real (wilsonGoodSlice L B m ε s) := by
    let gObs : MathIR.YM.OsterwalderSeiler.BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)) :=
      ⟨(wilsonGoodSlice L B m ε s).indicator (fun _ => (1 : ℝ)),
        measurable_const.indicator (measurableSet_wilsonGoodSlice L B m ε s),
        ⟨1, fun U => by
          by_cases h : U ∈ wilsonGoodSlice L B m ε s
          · simp [Set.indicator_of_mem h]
          · simp [Set.indicator_of_notMem h]⟩⟩
    have hm0 := (vacuumThreeSliceLaw_threeSliceLaw E).marg_0 gObs
    have hL_eq : (threeSliceLaw E).real (wilsonGoodExterior L B m ε s) =
        ∫ ω, gObs (Y0 ω) ∂(threeSliceLaw E) := by
      have hset : wilsonGoodExterior L B m ε s = Y0 ⁻¹' (wilsonGoodSlice L B m ε s) :=
        wilsonGoodExterior_eq_preimage_wilsonGoodSlice L B m ε s
      rw [hset, ← mul_one ((threeSliceLaw E).real _), ← smul_eq_mul, ← setIntegral_const,
        ← integral_indicator ((vacuumThreeSliceLaw_threeSliceLaw E).meas_0
          (measurableSet_wilsonGoodSlice L B m ε s))]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      by_cases h : Y0 ω ∈ wilsonGoodSlice L B m ε s
      · change (Y0 ⁻¹' wilsonGoodSlice L B m ε s).indicator (fun _ => (1 : ℝ)) ω =
          (wilsonGoodSlice L B m ε s).indicator (fun _ => (1 : ℝ)) (Y0 ω)
        simp [h]
      · change (Y0 ⁻¹' wilsonGoodSlice L B m ε s).indicator (fun _ => (1 : ℝ)) ω =
          (wilsonGoodSlice L B m ε s).indicator (fun _ => (1 : ℝ)) (Y0 ω)
        simp [h]
    have hR_eq : (groundStateMeasure E).real (wilsonGoodSlice L B m ε s) =
        ∫ U, gObs U ∂(groundStateMeasure E) := by
      rw [← mul_one ((groundStateMeasure E).real _), ← smul_eq_mul, ← setIntegral_const,
        ← integral_indicator (measurableSet_wilsonGoodSlice L B m ε s)]
      rfl
    rw [hL_eq, hR_eq, hm0]
  rw [heq]
  exact wilsonGoodSlice_le_double_exp_pointwise hℓ hΛ hε0 hε_lt s hB hm hL hβ0 hL_phys E

end PointwiseDoubleExp

-- ============================================================================
-- Section 2: Super-Polynomial Collapse `π(G_s) = o(a^p)` for Every Fixed `p : ℝ`
-- ============================================================================

section SuperpolyCollapse

/-- Elementary quadratic-vs-linear lower bound: for `c₀ > 0`, `γ > 0`, and any `A : ℝ`,
`c₀ * exp(γ * β) - A * β → +∞` as `β → +∞` (proved cleanly via `exp u ≥ 1 + u + u² / 2` for `u ≥ 0`). -/
lemma tendsto_exp_sub_linear_atTop {c₀ γ : ℝ} (hc₀ : 0 < c₀) (hγ : 0 < γ) (A : ℝ) :
    Tendsto (fun x : ℝ => c₀ * Real.exp (γ * x) - A * x) atTop atTop := by
  have hpoly : Tendsto (fun x : ℝ => (c₀ * γ ^ 2 / 2) * x ^ 2 + (c₀ * γ - A) * x + c₀) atTop atTop := by
    have h1 : Tendsto (fun x : ℝ => x * ((c₀ * γ ^ 2 / 2) * x + (c₀ * γ - A))) atTop atTop :=
      Filter.Tendsto.atTop_mul_atTop₀ tendsto_id
        ((Filter.Tendsto.const_mul_atTop (by positivity : 0 < c₀ * γ ^ 2 / 2) tendsto_id).atTop_add
          tendsto_const_nhds)
    have h2 := h1.atTop_add (tendsto_const_nhds (x := c₀))
    refine h2.congr fun x => by ring
  refine Filter.tendsto_atTop_mono' atTop ?_ hpoly
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have hu : 0 ≤ γ * x := mul_nonneg hγ.le hx
  have hexp : 1 + γ * x + (γ * x) ^ 2 / 2 ≤ Real.exp (γ * x) := by
    have hsum := Real.sum_le_exp_of_nonneg hu 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hmul := mul_le_mul_of_nonneg_left hexp hc₀.le
  linarith

/-- Exact power identity for `a = afSpacing Λ β`:
`((afSpacing Λ β) ^ p)⁻¹ = Λ ^ p * Real.exp (p * afExponent * β)` for `Λ > 0`. -/
lemma afSpacing_rpow_inv {Λ : ℝ} (hΛ : 0 < Λ) (β p : ℝ) :
    ((afSpacing Λ β) ^ p)⁻¹ = Λ ^ p * Real.exp (p * afExponent * β) := by
  rw [afSpacing_eq, Real.mul_rpow (inv_nonneg.mpr hΛ.le) (Real.exp_pos _).le,
    Real.inv_rpow hΛ.le, ← Real.exp_mul, mul_inv, inv_inv, ← Real.exp_neg]
  congr 1; congr 1; ring

/-- **MAIN THEOREM 1 (`π(G_s) = o(a^p)` for EVERY fixed `p : ℝ`):**
Along any 1-loop cutoff trajectory (`β_k → +∞`, `L_k = 2 m_k B_k ≥ ℓ / afSpacing Λ β_k`)
and for EVERY fixed defect threshold `0 < ε < π² / 11` and EVERY real power `p : ℝ`
(in particular `p = 1`, i.e., `a = afSpacing Λ β`, and `p = 2`, i.e., `a²`),
  `(groundStateMeasure (E k)).real (wilsonGoodSlice (L k) (B k) (m k) ε s) / (afSpacing Λ (β k)) ^ p → 0`. -/
theorem wilsonGoodSlice_div_afSpacing_pow_tendsto_zero
    {ℓ Λ ε : ℝ} (hℓ : 0 < ℓ) (hΛ : 0 < Λ) (hε0 : 0 < ε) (hε_lt : ε < Real.pi ^ 2 / 11)
    (s : ShiftClass) (p : ℝ)
    (L B m : ℕ → ℕ) [∀ k, NeZero (L k)] (β : ℕ → ℝ)
    (hB : ∀ k, 4 ≤ B k) (hm : ∀ k, 1 ≤ m k) (hL : ∀ k, L k = 2 * m k * B k)
    (hβ0 : ∀ k, 0 ≤ β k)
    (hL_phys : ∀ k, ℓ / afSpacing Λ (β k) ≤ (L k : ℝ))
    (hβ_top : Tendsto β atTop atTop)
    (E : ∀ k, PrincipalEigenpair (spatialTorus3D (L k)) (β k)) :
    Tendsto (fun k => (groundStateMeasure (E k)).real (wilsonGoodSlice (L k) (B k) (m k) ε s) /
        (afSpacing Λ (β k)) ^ p) atTop (𝓝 0) := by
  set c₀ := gapPlaneExpPrefactor ℓ Λ ε
  set γ := gapPlaneExpRate ε
  have hc₀ : 0 < c₀ := gapPlaneExpPrefactor_pos hℓ hΛ hε0 hε_lt
  have hγ : 0 < γ := gapPlaneExpRate_pos hε_lt
  have ha_pos : ∀ k, 0 < afSpacing Λ (β k) := fun k => by
    rw [afSpacing_eq]; exact mul_pos (inv_pos.mpr hΛ) (Real.exp_pos _)
  have hub : ∀ k, (groundStateMeasure (E k)).real (wilsonGoodSlice (L k) (B k) (m k) ε s) /
        (afSpacing Λ (β k)) ^ p ≤
      Λ ^ p * Real.exp (-(c₀ * Real.exp (γ * β k) - p * afExponent * β k)) := by
    intro k
    have hpt := wilsonGoodSlice_le_double_exp_pointwise hℓ hΛ hε0 hε_lt s
      (hB k) (hm k) (hL k) (hβ0 k) (hL_phys k) (E k)
    rw [div_eq_mul_inv, afSpacing_rpow_inv hΛ (β k) p]
    have hpos : 0 ≤ Λ ^ p * Real.exp (p * afExponent * β k) :=
      mul_nonneg (Real.rpow_pos_of_pos hΛ p).le (Real.exp_pos _).le
    calc (groundStateMeasure (E k)).real (wilsonGoodSlice (L k) (B k) (m k) ε s) *
          (Λ ^ p * Real.exp (p * afExponent * β k))
        ≤ Real.exp (-(c₀ * Real.exp (γ * β k))) * (Λ ^ p * Real.exp (p * afExponent * β k)) :=
          mul_le_mul_of_nonneg_right hpt hpos
      _ = Λ ^ p * (Real.exp (-(c₀ * Real.exp (γ * β k))) * Real.exp (p * afExponent * β k)) := by
          ring
      _ = Λ ^ p * Real.exp (-(c₀ * Real.exp (γ * β k) - p * afExponent * β k)) := by
          rw [← Real.exp_add]; congr 2; ring
  have htend_top : Tendsto (fun k => c₀ * Real.exp (γ * β k) - p * afExponent * β k) atTop atTop :=
    (tendsto_exp_sub_linear_atTop hc₀ hγ (p * afExponent)).comp hβ_top
  have htend_zero : Tendsto (fun k => Λ ^ p * Real.exp (-(c₀ * Real.exp (γ * β k) - p * afExponent * β k)))
      atTop (𝓝 0) := by
    simpa [mul_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp htend_top).const_mul (Λ ^ p)
  exact squeeze_zero (fun k => div_nonneg measureReal_nonneg (Real.rpow_pos_of_pos (ha_pos k) p).le)
    hub htend_zero

/-- Three-slice law form of `π(G_s) = o(a^p)` for `threeSliceLaw E` on `wilsonGoodExterior`. -/
theorem threeSliceLaw_wilsonGoodExterior_div_afSpacing_pow_tendsto_zero
    {ℓ Λ ε : ℝ} (hℓ : 0 < ℓ) (hΛ : 0 < Λ) (hε0 : 0 < ε) (hε_lt : ε < Real.pi ^ 2 / 11)
    (s : ShiftClass) (p : ℝ)
    (L B m : ℕ → ℕ) [∀ k, NeZero (L k)] (β : ℕ → ℝ)
    (hB : ∀ k, 4 ≤ B k) (hm : ∀ k, 1 ≤ m k) (hL : ∀ k, L k = 2 * m k * B k)
    (hβ0 : ∀ k, 0 ≤ β k)
    (hL_phys : ∀ k, ℓ / afSpacing Λ (β k) ≤ (L k : ℝ))
    (hβ_top : Tendsto β atTop atTop)
    (E : ∀ k, PrincipalEigenpair (spatialTorus3D (L k)) (β k)) :
    Tendsto (fun k => (threeSliceLaw (E k)).real (wilsonGoodExterior (L k) (B k) (m k) ε s) /
        (afSpacing Λ (β k)) ^ p) atTop (𝓝 0) := by
  have h1 := wilsonGoodSlice_div_afSpacing_pow_tendsto_zero hℓ hΛ hε0 hε_lt s p
    L B m β hB hm hL hβ0 hL_phys hβ_top E
  refine h1.congr fun k => ?_
  have heq : (groundStateMeasure (E k)).real (wilsonGoodSlice (L k) (B k) (m k) ε s) =
      (threeSliceLaw (E k)).real (wilsonGoodExterior (L k) (B k) (m k) ε s) := by
    let gObs : MathIR.YM.OsterwalderSeiler.BoundedMeasurableObs (SpatialConfig (spatialTorus3D (L k))) :=
      ⟨(wilsonGoodSlice (L k) (B k) (m k) ε s).indicator (fun _ => (1 : ℝ)),
        measurable_const.indicator (measurableSet_wilsonGoodSlice (L k) (B k) (m k) ε s),
        ⟨1, fun U => by
          by_cases h : U ∈ wilsonGoodSlice (L k) (B k) (m k) ε s
          · simp [Set.indicator_of_mem h]
          · simp [Set.indicator_of_notMem h]⟩⟩
    have hm0 := (vacuumThreeSliceLaw_threeSliceLaw (E k)).marg_0 gObs
    have hL_eq : (threeSliceLaw (E k)).real (wilsonGoodExterior (L k) (B k) (m k) ε s) =
        ∫ ω, gObs (Y0 ω) ∂(threeSliceLaw (E k)) := by
      have hset : wilsonGoodExterior (L k) (B k) (m k) ε s =
          Y0 ⁻¹' (wilsonGoodSlice (L k) (B k) (m k) ε s) :=
        wilsonGoodExterior_eq_preimage_wilsonGoodSlice (L k) (B k) (m k) ε s
      rw [hset, ← mul_one ((threeSliceLaw (E k)).real _), ← smul_eq_mul, ← setIntegral_const,
        ← integral_indicator ((vacuumThreeSliceLaw_threeSliceLaw (E k)).meas_0
          (measurableSet_wilsonGoodSlice (L k) (B k) (m k) ε s))]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      by_cases h : Y0 ω ∈ wilsonGoodSlice (L k) (B k) (m k) ε s
      · change (Y0 ⁻¹' wilsonGoodSlice (L k) (B k) (m k) ε s).indicator (fun _ => (1 : ℝ)) ω =
          (wilsonGoodSlice (L k) (B k) (m k) ε s).indicator (fun _ => (1 : ℝ)) (Y0 ω)
        simp [h]
      · change (Y0 ⁻¹' wilsonGoodSlice (L k) (B k) (m k) ε s).indicator (fun _ => (1 : ℝ)) ω =
          (wilsonGoodSlice (L k) (B k) (m k) ε s).indicator (fun _ => (1 : ℝ)) (Y0 ω)
        simp [h]
    have hR_eq : (groundStateMeasure (E k)).real (wilsonGoodSlice (L k) (B k) (m k) ε s) =
        ∫ U, gObs U ∂(groundStateMeasure (E k)) := by
      rw [← mul_one ((groundStateMeasure (E k)).real _), ← smul_eq_mul, ← setIntegral_const,
        ← integral_indicator (measurableSet_wilsonGoodSlice (L k) (B k) (m k) ε s)]
      rfl
    rw [hL_eq, hR_eq, hm0]
  rw [heq]

end SuperpolyCollapse

-- ============================================================================
-- Section 3: Killed-Chain Stationary Indicator Obstruction (`λ_B = o(a^p)`)
-- ============================================================================

section KilledIndicatorObstruction

/-- Lightweight stationary indicator upper-bound interface (`seq 3822` / `seq 3827` / `seq 3841`),
avoiding duplication of `agy-ym-canonical-chain`'s symmetrized path-shift operator `K`:
for any stationary operator `K` and event `B` with complement `G`, testing the killed Rayleigh
quotient on `1_B` gives `λ_B ≤ stationary_flow(B, G) / law(B) ≤ law(G) / law(B) = π_G / π_B`. -/
def KilledIndicatorUpperBound (π_G π_B lam_B : ℝ) : Prop :=
  0 ≤ lam_B ∧ 0 < π_B ∧ π_G + π_B = 1 ∧ lam_B ≤ π_G / π_B

/-- **MAIN THEOREM 2 (`λ_B = o(a^p)` on the Global Complement `B_s = G_sᶜ`):**
For any sequence `lam_B k` obeying `KilledIndicatorUpperBound (π_k(G_s)) (π_k(B_s)) (lam_B k)`
along the 1-loop trajectory and any fixed `0 < ε < π² / 11` and `p : ℝ`:
  `Tendsto (fun k => lam_B k / (afSpacing Λ (β k)) ^ p) atTop (𝓝 0)`. -/
theorem killed_lambda_div_afSpacing_pow_tendsto_zero
    {ℓ Λ ε : ℝ} (hℓ : 0 < ℓ) (hΛ : 0 < Λ) (hε0 : 0 < ε) (hε_lt : ε < Real.pi ^ 2 / 11)
    (s : ShiftClass) (p : ℝ)
    (L B m : ℕ → ℕ) [∀ k, NeZero (L k)] (β : ℕ → ℝ)
    (hB : ∀ k, 4 ≤ B k) (hm : ∀ k, 1 ≤ m k) (hL : ∀ k, L k = 2 * m k * B k)
    (hβ0 : ∀ k, 0 ≤ β k)
    (hL_phys : ∀ k, ℓ / afSpacing Λ (β k) ≤ (L k : ℝ))
    (hβ_top : Tendsto β atTop atTop)
    (E : ∀ k, PrincipalEigenpair (spatialTorus3D (L k)) (β k))
    (π_B lam_B : ℕ → ℝ)
    (hkill : ∀ k, KilledIndicatorUpperBound
      ((groundStateMeasure (E k)).real (wilsonGoodSlice (L k) (B k) (m k) ε s))
      (π_B k) (lam_B k)) :
    Tendsto (fun k => lam_B k / (afSpacing Λ (β k)) ^ p) atTop (𝓝 0) := by
  have hG_zero := wilsonGoodSlice_tendsto_zero_along_afTrajectory hℓ hΛ hε0 hε_lt s
    L B m β hB hm hL hβ0 hL_phys hβ_top E
  have hG_div := wilsonGoodSlice_div_afSpacing_pow_tendsto_zero hℓ hΛ hε0 hε_lt s p
    L B m β hB hm hL hβ0 hL_phys hβ_top E
  have hB_one : Tendsto π_B atTop (𝓝 1) := by
    have h1 : Tendsto (fun k => 1 - (groundStateMeasure (E k)).real (wilsonGoodSlice (L k) (B k) (m k) ε s))
        atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hG_zero
    rw [sub_zero] at h1
    refine h1.congr fun k => ?_
    linarith [(hkill k).2.2.1]
  have hquot_zero : Tendsto (fun k =>
      ((groundStateMeasure (E k)).real (wilsonGoodSlice (L k) (B k) (m k) ε s) /
        (afSpacing Λ (β k)) ^ p) / π_B k) atTop (𝓝 0) := by
    have hdiv := hG_div.div hB_one one_ne_zero
    rw [zero_div] at hdiv
    exact hdiv
  have ha_pos : ∀ k, 0 < afSpacing Λ (β k) := fun k => by
    rw [afSpacing_eq]; exact mul_pos (inv_pos.mpr hΛ) (Real.exp_pos _)
  refine squeeze_zero (fun k => div_nonneg (hkill k).1 (Real.rpow_pos_of_pos (ha_pos k) p).le)
    (fun k => ?_) hquot_zero
  have hle := div_le_div_of_nonneg_right (hkill k).2.2.2 (Real.rpow_pos_of_pos (ha_pos k) p).le
  simpa [div_div, mul_comm] using hle

/-- **MAIN COROLLARY (No `λ_B ≥ c · a^p` Lower Bound on Global `B_s = G_sᶜ`):**
For EVERY fixed `0 < ε < π² / 11` and EVERY fixed `p : ℝ` (including `p = 1`, i.e., `λ_B ≥ c · a`),
it is impossible for `lam_B k` obeying `KilledIndicatorUpperBound` to satisfy
`∃ c > 0, ∀ᶠ k, c * (afSpacing Λ (β k)) ^ p ≤ lam_B k`. -/
theorem not_exists_killed_lambda_ge_const_mul_afSpacing_pow
    {ℓ Λ ε : ℝ} (hℓ : 0 < ℓ) (hΛ : 0 < Λ) (hε0 : 0 < ε) (hε_lt : ε < Real.pi ^ 2 / 11)
    (s : ShiftClass) (p : ℝ)
    (L B m : ℕ → ℕ) [∀ k, NeZero (L k)] (β : ℕ → ℝ)
    (hB : ∀ k, 4 ≤ B k) (hm : ∀ k, 1 ≤ m k) (hL : ∀ k, L k = 2 * m k * B k)
    (hβ0 : ∀ k, 0 ≤ β k)
    (hL_phys : ∀ k, ℓ / afSpacing Λ (β k) ≤ (L k : ℝ))
    (hβ_top : Tendsto β atTop atTop)
    (E : ∀ k, PrincipalEigenpair (spatialTorus3D (L k)) (β k))
    (π_B lam_B : ℕ → ℝ)
    (hkill : ∀ k, KilledIndicatorUpperBound
      ((groundStateMeasure (E k)).real (wilsonGoodSlice (L k) (B k) (m k) ε s))
      (π_B k) (lam_B k)) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, c * (afSpacing Λ (β k)) ^ p ≤ lam_B k := by
  rintro ⟨c, hc, hev⟩
  have hzero := killed_lambda_div_afSpacing_pow_tendsto_zero hℓ hΛ hε0 hε_lt s p
    L B m β hB hm hL hβ0 hL_phys hβ_top E π_B lam_B hkill
  have ha_pos : ∀ k, 0 < afSpacing Λ (β k) := fun k => by
    rw [afSpacing_eq]; exact mul_pos (inv_pos.mpr hΛ) (Real.exp_pos _)
  have hlt : ∀ᶠ k in atTop, lam_B k / (afSpacing Λ (β k)) ^ p < c :=
    hzero.eventually (gt_mem_nhds hc)
  obtain ⟨k, h1, h2⟩ := (hev.and hlt).exists
  have hpow_pos : 0 < (afSpacing Λ (β k)) ^ p := Real.rpow_pos_of_pos (ha_pos k) p
  have hge : c ≤ lam_B k / (afSpacing Λ (β k)) ^ p := (le_div_iff₀ hpow_pos).mpr h1
  linarith

end KilledIndicatorObstruction

-- ============================================================================
-- Section 4: Localized Wilson Exterior Event Interface (Preserving `exteriorSigma`)
-- ============================================================================

section LocalizedExteriorInterface

/-- Generalized exterior-plaquette good event on a single slice for ANY plaquette subset `Q`:
every plaquette `q ∈ Q` has Wilson defect `1 - halfReTr (plaqHolonomy U q) ≤ ε`.
Ready to be instantiated by any block-local collar or future Stage-15 prescribed-fiber shell `Q`. -/
def wilsonPlaqSetGoodSlice (L : ℕ) [NeZero L] (Q : Set (spatialTorus3D L).Plaq) (ε : ℝ) :
    Set (SpatialConfig (spatialTorus3D L)) :=
  {U | ∀ q ∈ Q, 1 - halfReTr (plaqHolonomy (spatialTorus3D L) U q) ≤ ε}

/-- Three-slice pullback `Y0 ⁻¹' (wilsonPlaqSetGoodSlice L Q ε)`. -/
def wilsonPlaqSetGoodExterior (L : ℕ) [NeZero L] (Q : Set (spatialTorus3D L).Plaq) (ε : ℝ) :
    Set (ThreeSliceConfig (spatialTorus3D L)) :=
  {p | ∀ q ∈ Q, 1 - halfReTr (plaqHolonomy (spatialTorus3D L) (Y0 p) q) ≤ ε}

lemma wilsonPlaqSetGoodExterior_eq_preimage (L : ℕ) [NeZero L]
    (Q : Set (spatialTorus3D L).Plaq) (ε : ℝ) :
    wilsonPlaqSetGoodExterior L Q ε = Y0 ⁻¹' (wilsonPlaqSetGoodSlice L Q ε) := rfl

/-- Monotonicity: any exterior plaquette subset `Q` gives a LARGER good event than the global
`wilsonGoodSlice` / `wilsonGoodExterior`. -/
lemma wilsonGoodSlice_subset_plaqSetGoodSlice {L B m : ℕ} [NeZero L] {ε : ℝ} {s : ShiftClass}
    {Q : Set (spatialTorus3D L).Plaq}
    (hQ_ext : ∀ q ∈ Q, ∀ k : Fin 4, plaqEdge (spatialTorus3D L) q k ∉ activeBlockEdges L B m s) :
    wilsonGoodSlice L B m ε s ⊆ wilsonPlaqSetGoodSlice L Q ε :=
  fun _ hU q hq => hU q (hQ_ext q hq)

lemma wilsonGoodExterior_subset_plaqSetGoodExterior {L B m : ℕ} [NeZero L] {ε : ℝ} {s : ShiftClass}
    {Q : Set (spatialTorus3D L).Plaq}
    (hQ_ext : ∀ q ∈ Q, ∀ k : Fin 4, plaqEdge (spatialTorus3D L) q k ∉ activeBlockEdges L B m s) :
    wilsonGoodExterior L B m ε s ⊆ wilsonPlaqSetGoodExterior L Q ε :=
  fun _ hp q hq => hp q (hQ_ext q hq)

/-- **Exact `exteriorSigma L B m s`-measurability for ANY exterior plaquette set `Q`:**
preserves the exact center/conditioning geometry of `SU2ThreeSliceBadExteriorVarianceBridge`
(membership depends only on the exterior projection). -/
theorem measurableSet_wilsonPlaqSetGoodExterior (L B m : ℕ) [NeZero L] (ε : ℝ) (s : ShiftClass)
    {Q : Set (spatialTorus3D L).Plaq}
    (hQ_ext : ∀ q ∈ Q, ∀ k : Fin 4, plaqEdge (spatialTorus3D L) q k ∉ activeBlockEdges L B m s) :
    MeasurableSet[exteriorSigma L B m s] (wilsonPlaqSetGoodExterior L Q ε) := by
  have hproj : Measurable[exteriorSigma L B m s] (exteriorProj L B m s) :=
    Measurable.of_comap_le le_rfl
  have hset : wilsonPlaqSetGoodExterior L Q ε =
      ⋂ q ∈ Q, {p : ThreeSliceConfig (spatialTorus3D L) |
        1 - halfReTr (plaqHolonomy (spatialTorus3D L) (Y0 p) q) ≤ ε} := by
    ext p; simp [wilsonPlaqSetGoodExterior]
  rw [hset]
  refine MeasurableSet.biInter (Set.to_countable Q) fun q hq => ?_
  have hfun_eq : (fun p : ThreeSliceConfig (spatialTorus3D L) =>
        1 - halfReTr (plaqHolonomy (spatialTorus3D L) (Y0 p) q)) =
      (fun u => 1 - halfReTr (plaqHolonomy (spatialTorus3D L) (extToConfig L B m s u) q)) ∘
        (fun r => r.2.2) ∘ exteriorProj L B m s := by
    funext p
    have hhol : plaqHolonomy (spatialTorus3D L) (Y0 p) q =
        plaqHolonomy (spatialTorus3D L) (extToConfig L B m s (exteriorProj L B m s p).2.2) q := by
      unfold plaqHolonomy
      have h0 := hQ_ext q hq ⟨0, by omega⟩
      have h1 := hQ_ext q hq ⟨1, by omega⟩
      have h2 := hQ_ext q hq ⟨2, by omega⟩
      have h3 := hQ_ext q hq ⟨3, by omega⟩
      simp only [plaqEdge] at h0 h1 h2 h3
      simp only [extToConfig, exteriorProj, dif_pos h0, dif_pos h1, dif_pos h2, dif_pos h3]
    rw [hhol]; rfl
  have hmeas_ext : Measurable (fun u : {e : (spatialTorus3D L).Edge // e ∉ activeBlockEdges L B m s} → SU2Mat =>
      1 - halfReTr (plaqHolonomy (spatialTorus3D L) (extToConfig L B m s u) q)) := by
    have hext_meas : Measurable (extToConfig L B m s) := by
      refine measurable_pi_lambda _ fun e => ?_
      unfold extToConfig
      by_cases he : e ∉ activeBlockEdges L B m s
      · simp only [dif_pos he]
        exact measurable_pi_apply (⟨e, he⟩ : {e : (spatialTorus3D L).Edge // e ∉ activeBlockEdges L B m s})
      · simp only [dif_neg he]
        exact measurable_const
    have hhol_meas : Measurable (fun U : SpatialConfig (spatialTorus3D L) =>
        plaqHolonomy (spatialTorus3D L) U q) := by
      unfold plaqHolonomy
      exact (((measurable_pi_apply ((spatialTorus3D L).p0 q)).mul
        (measurable_pi_apply ((spatialTorus3D L).p1 q))).mul
        (continuous_inv.measurable.comp (measurable_pi_apply ((spatialTorus3D L).p2 q)))).mul
        (continuous_inv.measurable.comp (measurable_pi_apply ((spatialTorus3D L).p3 q)))
    exact measurable_const.sub (measurable_halfReTr.comp (hhol_meas.comp hext_meas))
  have hmeas_p : Measurable[exteriorSigma L B m s] (fun p : ThreeSliceConfig (spatialTorus3D L) =>
      1 - halfReTr (plaqHolonomy (spatialTorus3D L) (Y0 p) q)) := by
    rw [hfun_eq]
    exact (hmeas_ext.comp (measurable_snd.comp measurable_snd)).comp hproj
  exact hmeas_p (measurableSet_Iic (a := ε))

/-- Coordinate sites for a forward box of length `2 * B + 2 * r`, starting at
`2 * B * j_dir + s_dir.val * B` modulo `L`. Exterior plaquettes are selected separately. -/
def localBoxSites1D (L B : ℕ) [NeZero L] (s_dir : Fin 2) (j_dir : ℕ) (r : ℕ) : Finset (Fin L) :=
  (Finset.range (2 * B + 2 * r)).image fun t : ℕ =>
    ⟨(2 * B * j_dir + s_dir.val * B + t) % L, Nat.mod_lt _ (NeZero.pos L)⟩

lemma localBoxSites1D_card_le (L B : ℕ) [NeZero L] (s_dir : Fin 2) (j_dir r : ℕ) :
    (localBoxSites1D L B s_dir j_dir r).card ≤ 2 * B + 2 * r := by
  unfold localBoxSites1D
  exact Finset.card_image_le.trans (by simp)

/-- All exterior plaquettes whose base site lies in the localized 3D collar box around block `j`. -/
def localBoxExteriorPlaqs (L B m : ℕ) [NeZero L] (s : ShiftClass)
    (j : Fin m × Fin m × Fin m) (r : ℕ) : Finset (spatialTorus3D L).Plaq :=
  let sx := localBoxSites1D L B s.1 j.1.val r
  let sy := localBoxSites1D L B s.2.1 j.2.1.val r
  let sz := localBoxSites1D L B s.2.2 j.2.2.val r
  ((sx.product (sy.product sz)).product (Finset.univ : Finset (Fin 3))).filter fun q =>
    ∀ k : Fin 4, plaqEdge (spatialTorus3D L) q k ∉ activeBlockEdges L B m s

lemma localBoxExteriorPlaqs_exterior (L B m : ℕ) [NeZero L] (s : ShiftClass)
    (j : Fin m × Fin m × Fin m) (r : ℕ) :
    ∀ q ∈ (localBoxExteriorPlaqs L B m s j r : Set (spatialTorus3D L).Plaq),
      ∀ k : Fin 4, plaqEdge (spatialTorus3D L) q k ∉ activeBlockEdges L B m s := by
  intro q hq
  simp only [Finset.mem_coe, localBoxExteriorPlaqs, Finset.mem_filter] at hq
  exact hq.2

/-- **Volume-Independent Plaquette Count (`m`- and `L`-Independent):**
`|(localBoxExteriorPlaqs L B m s j r)| ≤ 3 * (2 * B + 2 * r) ^ 3`, completely independent of
the number of blocks `m` and global torus side `L` for fixed `B,r`. -/
theorem localBoxExteriorPlaqs_card_le (L B m : ℕ) [NeZero L] (s : ShiftClass)
    (j : Fin m × Fin m × Fin m) (r : ℕ) :
    (localBoxExteriorPlaqs L B m s j r).card ≤ 3 * (2 * B + 2 * r) ^ 3 := by
  unfold localBoxExteriorPlaqs
  refine (Finset.card_filter_le _ _).trans ?_
  change (((localBoxSites1D L B s.1 j.1.val r ×ˢ
      (localBoxSites1D L B s.2.1 j.2.1.val r ×ˢ localBoxSites1D L B s.2.2 j.2.2.val r)) ×ˢ
      (Finset.univ : Finset (Fin 3))).card) ≤ 3 * (2 * B + 2 * r) ^ 3
  rw [Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_univ,
    Fintype.card_fin]
  have hx := localBoxSites1D_card_le L B s.1 j.1.val r
  have hy := localBoxSites1D_card_le L B s.2.1 j.2.1.val r
  have hz := localBoxSites1D_card_le L B s.2.2 j.2.2.val r
  have hprod : (localBoxSites1D L B s.1 j.1.val r).card *
      ((localBoxSites1D L B s.2.1 j.2.1.val r).card *
        (localBoxSites1D L B s.2.2 j.2.2.val r).card) ≤ (2 * B + 2 * r) ^ 3 := by
    calc (localBoxSites1D L B s.1 j.1.val r).card *
          ((localBoxSites1D L B s.2.1 j.2.1.val r).card *
            (localBoxSites1D L B s.2.2 j.2.2.val r).card)
        ≤ (2 * B + 2 * r) * ((2 * B + 2 * r) * (2 * B + 2 * r)) :=
          Nat.mul_le_mul hx (Nat.mul_le_mul hy hz)
      _ = (2 * B + 2 * r) ^ 3 := by ring
  calc (localBoxSites1D L B s.1 j.1.val r).card *
        ((localBoxSites1D L B s.2.1 j.2.1.val r).card *
          (localBoxSites1D L B s.2.2 j.2.2.val r).card) * 3
      ≤ (2 * B + 2 * r) ^ 3 * 3 := Nat.mul_le_mul_right 3 hprod
    _ = 3 * (2 * B + 2 * r) ^ 3 := Nat.mul_comm _ _

/-- Instant `exteriorSigma`-measurability for the concrete block-localized collar event. -/
theorem measurableSet_localBoxGoodExterior (L B m : ℕ) [NeZero L] (ε : ℝ) (s : ShiftClass)
    (j : Fin m × Fin m × Fin m) (r : ℕ) :
    MeasurableSet[exteriorSigma L B m s]
      (wilsonPlaqSetGoodExterior L (localBoxExteriorPlaqs L B m s j r : Set (spatialTorus3D L).Plaq) ε) :=
  measurableSet_wilsonPlaqSetGoodExterior L B m ε s (localBoxExteriorPlaqs_exterior L B m s j r)

end LocalizedExteriorInterface

end MathIR.YM.SU2GlobalGoodSuperpolyKilledObstruction

#print axioms MathIR.YM.SU2GlobalGoodSuperpolyKilledObstruction.gapPlaneExpRate_pos
#print axioms MathIR.YM.SU2GlobalGoodSuperpolyKilledObstruction.gapPlaneExpPrefactor_pos
#print axioms MathIR.YM.SU2GlobalGoodSuperpolyKilledObstruction.wilsonGoodSlice_le_double_exp_pointwise
#print axioms MathIR.YM.SU2GlobalGoodSuperpolyKilledObstruction.threeSliceLaw_wilsonGoodExterior_le_double_exp_pointwise
#print axioms MathIR.YM.SU2GlobalGoodSuperpolyKilledObstruction.wilsonGoodSlice_div_afSpacing_pow_tendsto_zero
#print axioms MathIR.YM.SU2GlobalGoodSuperpolyKilledObstruction.threeSliceLaw_wilsonGoodExterior_div_afSpacing_pow_tendsto_zero
#print axioms MathIR.YM.SU2GlobalGoodSuperpolyKilledObstruction.killed_lambda_div_afSpacing_pow_tendsto_zero
#print axioms MathIR.YM.SU2GlobalGoodSuperpolyKilledObstruction.not_exists_killed_lambda_ge_const_mul_afSpacing_pow
#print axioms MathIR.YM.SU2GlobalGoodSuperpolyKilledObstruction.measurableSet_wilsonPlaqSetGoodExterior
#print axioms MathIR.YM.SU2GlobalGoodSuperpolyKilledObstruction.localBoxExteriorPlaqs_card_le
#print axioms MathIR.YM.SU2GlobalGoodSuperpolyKilledObstruction.measurableSet_localBoxGoodExterior
