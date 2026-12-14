/-
  MathIR/YM/SU2ActualKilledLambdaAndCenteredCollarBridge.lean

  Actual `killedLambdaK` Super-Polynomial Obstruction on `(wilsonGoodExterior)ᶜ`
  and Explicit Centered-Collar Local Shell Geometry & Stationary-Law Positivity

  Status: kernel-checked exploratory_research module
  (`2026-12-02`; `leanprover/lean4:v4.32.0`, targeted Mathlib imports only, zero `sorry`, zero
  `admit`, zero `axiom`, zero `native_decide`, zero warnings, standard axioms
  `[propext, Classical.choice, Quot.sound]`).

  Mathematical content (dispatch items `seq 3853` & `seq 3854`):
  1. **Unconditional composition with actual `killedLambdaK` (`SU2ThreeSlicePathShiftKilledBridge`):**
     - `actual_killedIndicatorUpperBound_of_bad_pos`: derives `KilledIndicatorUpperBound` directly
       from `dirichletK_ind_middleSlice_eq_and_le` and `killedLambdaK_nonneg` for the actual
       symmetrized Wilson path-shift operator `K = (S + S*)/2` on `B = (wilsonGoodExterior)ᶜ`
       whenever `0 < π(B_slice)`.
     - `eventually_bad_slice_pos_along_afTrajectory`: derives eventual strict positivity
       `∀ᶠ k, 0 < (groundStateMeasure (E k)).real (wilsonGoodSlice (L k) (B k) (m k) ε s)ᶜ`
       from `wilsonGoodSlice_tendsto_zero_along_afTrajectory`.
     - `actual_killedLambdaK_div_afSpacing_pow_tendsto_zero` &
       `not_exists_actual_killedLambdaK_ge_const_mul_afSpacing_pow`: unconditional actual corollaries
       proving `killedLambdaK (E k) (wilsonGoodExterior ...)ᶜ / (afSpacing Λ (β k)) ^ p → 0`
       and ruling out `∃ c > 0, ∀ᶠ k, c * (afSpacing Λ (β k)) ^ p ≤ killedLambdaK ...` for EVERY
       fixed `0 < ε < π² / 11` and EVERY fixed `p : ℝ` (including `p = 1`, i.e., `λ_B ≥ c · a`).
  2. **Explicit centered-collar geometry (`seq 3854`):**
     - `centeredCollarSites1D L B m s j r`: in `shiftedCoord L B s` coordinates (where `inBlock1D`
       occupies `[2*B*j, 2*B*j + 2*B - 2)`), spans `[2*B*j - r, 2*B*j + 2*B + r)` mod `L` —
       a symmetric coordinate extension of the full stride cell of width `2 * B`.
     - `inBlock1D_mem_centeredCollarSites1D`: proves every site of `inBlock1D L B m s j` belongs
       to `centeredCollarSites1D L B m s j r` (for `r < L`, `L = 2 * m * B`).
     - `centeredCollarSites1D_card_le` (`≤ 2 * B + 2 * r`) and
       `centeredCollarExteriorPlaqs_card_le` (`≤ 3 * (2 * B + 2 * r) ^ 3`), independent of `m`
       and global torus side `L` while exposing the exact `(B, r)` dependence.
     - `measurableSet_centeredCollarGoodExterior`: exact `MeasurableSet[exteriorSigma L B m s]`.
  3. **Actual stationary-law test on localized shells (`seq 3853`):**
     - `groundStateMeasure_wilsonPlaqSetGoodSlice_pos` &
       `threeSliceLaw_wilsonPlaqSetGoodExterior_pos`: proves strict positivity
       `0 < (groundStateMeasure E).real (wilsonPlaqSetGoodSlice L Q ε)` and
       `0 < (threeSliceLaw E).real (wilsonPlaqSetGoodExterior L Q ε)` for every `ε > 0`,
       every `β : ℝ`, every `E`, and every plaquette set `Q` (in particular
       `centeredCollarExteriorPlaqs L B m s j r`).
     - Explicit scope boundary: no identification of the 4D pinned-fiber Stage-15 law with the
       3-slice stationary Wilson law is assumed or claimed.
-/

import MathIR.YM.SU2GlobalGoodSuperpolyKilledObstructionBridge
import MathIR.YM.SU2ThreeSlicePathShiftKilledBridge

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
open MathIR.YM.SU2GlobalGoodSuperpolyKilledObstruction
open MathIR.YM.SU2ThreeSlicePathShiftKilledBridge

namespace MathIR.YM.SU2ActualKilledLambdaAndCenteredCollar

-- ============================================================================
-- Section 1: Unconditional Composition with Actual `killedLambdaK`
-- ============================================================================

section ActualKilledLambdaComposition

/-- Derive `KilledIndicatorUpperBound` directly from the actual `killedLambdaK` indicator theorem
(`dirichletK_ind_middleSlice_eq_and_le` + `killedLambdaK_nonneg`) on `B = (wilsonGoodExterior)ᶜ`
whenever `0 < (groundStateMeasure E).real (wilsonGoodSlice L B m ε s)ᶜ`. -/
theorem actual_killedIndicatorUpperBound_of_bad_pos
    {L B m : ℕ} [NeZero L] {β ε : ℝ} (s : ShiftClass)
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (hbad_pos : 0 < (groundStateMeasure E).real (wilsonGoodSlice L B m ε s)ᶜ) :
    KilledIndicatorUpperBound
      ((groundStateMeasure E).real (wilsonGoodSlice L B m ε s))
      ((groundStateMeasure E).real (wilsonGoodSlice L B m ε s)ᶜ)
      (killedLambdaK E (wilsonGoodExterior L B m ε s)ᶜ) := by
  have hG_meas : MeasurableSet (wilsonGoodSlice L B m ε s) :=
    measurableSet_wilsonGoodSlice L B m ε s
  have hB_meas : MeasurableSet (wilsonGoodSlice L B m ε s)ᶜ := hG_meas.compl
  have hsum : (groundStateMeasure E).real (wilsonGoodSlice L B m ε s) +
      (groundStateMeasure E).real (wilsonGoodSlice L B m ε s)ᶜ = 1 := by
    rw [probReal_compl_eq_one_sub hG_meas]; ring
  have hpre : (wilsonGoodExterior L B m ε s)ᶜ = Y0 ⁻¹' (wilsonGoodSlice L B m ε s)ᶜ := by
    rw [wilsonGoodExterior_eq_preimage_wilsonGoodSlice]; rfl
  have hind := (dirichletK_ind_middleSlice_eq_and_le E (wilsonGoodSlice L B m ε s)ᶜ hB_meas).2.2
    hbad_pos
  rw [compl_compl, ← hpre] at hind
  exact ⟨killedLambdaK_nonneg E _, hbad_pos, hsum, hind⟩

/-- Along any 1-loop cutoff trajectory (`0 < ε < π² / 11`), the bad slice probability
`(groundStateMeasure (E k)).real (wilsonGoodSlice (L k) (B k) (m k) ε s)ᶜ` converges to `1`
and is therefore eventually strictly positive. -/
theorem eventually_bad_slice_pos_along_afTrajectory
    {ℓ Λ ε : ℝ} (hℓ : 0 < ℓ) (hΛ : 0 < Λ) (hε0 : 0 < ε) (hε_lt : ε < Real.pi ^ 2 / 11)
    (s : ShiftClass)
    (L B m : ℕ → ℕ) [∀ k, NeZero (L k)] (β : ℕ → ℝ)
    (hB : ∀ k, 4 ≤ B k) (hm : ∀ k, 1 ≤ m k) (hL : ∀ k, L k = 2 * m k * B k)
    (hβ0 : ∀ k, 0 ≤ β k)
    (hL_phys : ∀ k, ℓ / afSpacing Λ (β k) ≤ (L k : ℝ))
    (hβ_top : Tendsto β atTop atTop)
    (E : ∀ k, PrincipalEigenpair (spatialTorus3D (L k)) (β k)) :
    ∀ᶠ k in atTop, 0 < (groundStateMeasure (E k)).real (wilsonGoodSlice (L k) (B k) (m k) ε s)ᶜ := by
  have hG_zero := wilsonGoodSlice_tendsto_zero_along_afTrajectory hℓ hΛ hε0 hε_lt s
    L B m β hB hm hL hβ0 hL_phys hβ_top E
  have hB_one : Tendsto (fun k =>
      (groundStateMeasure (E k)).real (wilsonGoodSlice (L k) (B k) (m k) ε s)ᶜ) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k =>
        1 - (groundStateMeasure (E k)).real (wilsonGoodSlice (L k) (B k) (m k) ε s))
        atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hG_zero
    rw [sub_zero] at h1
    refine h1.congr fun k => ?_
    rw [probReal_compl_eq_one_sub (measurableSet_wilsonGoodSlice (L k) (B k) (m k) ε s)]
  exact hB_one.eventually (lt_mem_nhds zero_lt_one)

/-- **MAIN THEOREM 1 (Unconditional Actual `killedLambdaK = o(a^p)` on Global `B_s = G_sᶜ`):**
With ZERO abstract `KilledIndicatorUpperBound` hypothesis, for the ACTUAL symmetrized Wilson
triple shift operator `K = (S + S*)/2` (`killedLambdaK`), every fixed `0 < ε < π² / 11`, and
every fixed real power `p : ℝ` (including `p = 1` for `a = afSpacing Λ β` and `p = 2` for `a²`):
  `killedLambdaK (E k) (wilsonGoodExterior (L k) (B k) (m k) ε s)ᶜ / (afSpacing Λ (β k)) ^ p → 0`. -/
theorem actual_killedLambdaK_div_afSpacing_pow_tendsto_zero
    {ℓ Λ ε : ℝ} (hℓ : 0 < ℓ) (hΛ : 0 < Λ) (hε0 : 0 < ε) (hε_lt : ε < Real.pi ^ 2 / 11)
    (s : ShiftClass) (p : ℝ)
    (L B m : ℕ → ℕ) [∀ k, NeZero (L k)] (β : ℕ → ℝ)
    (hB : ∀ k, 4 ≤ B k) (hm : ∀ k, 1 ≤ m k) (hL : ∀ k, L k = 2 * m k * B k)
    (hβ0 : ∀ k, 0 ≤ β k)
    (hL_phys : ∀ k, ℓ / afSpacing Λ (β k) ≤ (L k : ℝ))
    (hβ_top : Tendsto β atTop atTop)
    (E : ∀ k, PrincipalEigenpair (spatialTorus3D (L k)) (β k)) :
    Tendsto (fun k =>
        killedLambdaK (E k) (wilsonGoodExterior (L k) (B k) (m k) ε s)ᶜ /
          (afSpacing Λ (β k)) ^ p) atTop (𝓝 0) := by
  have hev := eventually_bad_slice_pos_along_afTrajectory hℓ hΛ hε0 hε_lt s
    L B m β hB hm hL hβ0 hL_phys hβ_top E
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K₀, hK₀⟩ := hev
  -- Apply `killed_lambda_div_afSpacing_pow_tendsto_zero` on the shifted tail `k ↦ k + K₀`
  have hshift := killed_lambda_div_afSpacing_pow_tendsto_zero hℓ hΛ hε0 hε_lt s p
    (fun k => L (k + K₀)) (fun k => B (k + K₀)) (fun k => m (k + K₀)) (fun k => β (k + K₀))
    (fun k => hB (k + K₀)) (fun k => hm (k + K₀)) (fun k => hL (k + K₀))
    (fun k => hβ0 (k + K₀)) (fun k => hL_phys (k + K₀))
    (hβ_top.comp (tendsto_add_atTop_nat K₀))
    (fun k => E (k + K₀))
    (fun k => (groundStateMeasure (E (k + K₀))).real
      (wilsonGoodSlice (L (k + K₀)) (B (k + K₀)) (m (k + K₀)) ε s)ᶜ)
    (fun k => killedLambdaK (E (k + K₀))
      (wilsonGoodExterior (L (k + K₀)) (B (k + K₀)) (m (k + K₀)) ε s)ᶜ)
    (fun k => actual_killedIndicatorUpperBound_of_bad_pos s (E (k + K₀))
      (hK₀ (k + K₀) (Nat.le_add_left K₀ k)))
  exact (tendsto_add_atTop_iff_nat K₀).mp hshift

/-- **MAIN COROLLARY (No `killedLambdaK ≥ c · a^p` Lower Bound on Global `(wilsonGoodExterior)ᶜ`):**
For the ACTUAL symmetrized Wilson path-shift operator `K`, every fixed `0 < ε < π² / 11`, and
every fixed `p : ℝ` (including `p = 1`, i.e., `λ_B ≥ c · a`), it is impossible to have
`∃ c > 0, ∀ᶠ k, c * (afSpacing Λ (β k)) ^ p ≤ killedLambdaK (E k) (wilsonGoodExterior ...)ᶜ`. -/
theorem not_exists_actual_killedLambdaK_ge_const_mul_afSpacing_pow
    {ℓ Λ ε : ℝ} (hℓ : 0 < ℓ) (hΛ : 0 < Λ) (hε0 : 0 < ε) (hε_lt : ε < Real.pi ^ 2 / 11)
    (s : ShiftClass) (p : ℝ)
    (L B m : ℕ → ℕ) [∀ k, NeZero (L k)] (β : ℕ → ℝ)
    (hB : ∀ k, 4 ≤ B k) (hm : ∀ k, 1 ≤ m k) (hL : ∀ k, L k = 2 * m k * B k)
    (hβ0 : ∀ k, 0 ≤ β k)
    (hL_phys : ∀ k, ℓ / afSpacing Λ (β k) ≤ (L k : ℝ))
    (hβ_top : Tendsto β atTop atTop)
    (E : ∀ k, PrincipalEigenpair (spatialTorus3D (L k)) (β k)) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
      c * (afSpacing Λ (β k)) ^ p ≤
        killedLambdaK (E k) (wilsonGoodExterior (L k) (B k) (m k) ε s)ᶜ := by
  rintro ⟨c, hc, hev⟩
  have hzero := actual_killedLambdaK_div_afSpacing_pow_tendsto_zero hℓ hΛ hε0 hε_lt s p
    L B m β hB hm hL hβ0 hL_phys hβ_top E
  have ha_pos : ∀ k, 0 < afSpacing Λ (β k) := fun k => by
    rw [afSpacing_eq]; exact mul_pos (inv_pos.mpr hΛ) (Real.exp_pos _)
  have hlt : ∀ᶠ k in atTop,
      killedLambdaK (E k) (wilsonGoodExterior (L k) (B k) (m k) ε s)ᶜ /
        (afSpacing Λ (β k)) ^ p < c :=
    hzero.eventually (gt_mem_nhds hc)
  obtain ⟨k, h1, h2⟩ := (hev.and hlt).exists
  have hpow_pos : 0 < (afSpacing Λ (β k)) ^ p := Real.rpow_pos_of_pos (ha_pos k) p
  have hge : c ≤ killedLambdaK (E k) (wilsonGoodExterior (L k) (B k) (m k) ε s)ᶜ /
      (afSpacing Λ (β k)) ^ p := (le_div_iff₀ hpow_pos).mpr h1
  linarith

end ActualKilledLambdaComposition

-- ============================================================================
-- Section 2: Explicit Centered Collar Geometry (`seq 3854`)
-- ============================================================================

section CenteredCollarGeometry

/-- Exact 1D centered collar around the full RS-2 stride cell `j_dir` of width `2 * B`
in shift `s_dir : Fin 2`, with margin `r : ℕ` on each side before reduction modulo `L`:
in `shiftedCoord L B s_dir` coordinates (where `inBlock1D` occupies `[2*B*j, 2*B*j + 2*B - 2)`),
this Finset maps `t ∈ Finset.range (2 * B + 2 * r)` to
`x_t := (2 * B * j_dir + 2 * L - s_dir.val * B - r % L + t) % L`,
so `shiftedCoord L B s_dir x_t = (2 * B * j_dir + 2 * L - r % L + t) % L`. -/
def centeredCollarSites1D (L B : ℕ) [NeZero L] (s_dir : Fin 2) (j_dir : ℕ) (r : ℕ) :
    Finset (Fin L) :=
  (Finset.range (2 * B + 2 * r)).image fun t : ℕ =>
    ⟨(2 * B * j_dir + 2 * L - s_dir.val * B - r % L + t) % L, Nat.mod_lt _ (NeZero.pos L)⟩

lemma centeredCollarSites1D_card_le (L B : ℕ) [NeZero L] (s_dir : Fin 2) (j_dir r : ℕ) :
    (centeredCollarSites1D L B s_dir j_dir r).card ≤ 2 * B + 2 * r := by
  unfold centeredCollarSites1D
  exact Finset.card_image_le.trans (by simp)

/-- Exact `shiftedCoord` evaluation on any image element of `centeredCollarSites1D` (when `B ≤ L`):
the `- s_dir * B` and `+ s_dir * B` cancel identically mod `L`. -/
lemma shiftedCoord_centeredCollarSite {L B : ℕ} [NeZero L] (hBL : B ≤ L)
    (s_dir : Fin 2) (j_dir r t : ℕ) :
    shiftedCoord L B s_dir
      ⟨(2 * B * j_dir + 2 * L - s_dir.val * B - r % L + t) % L, Nat.mod_lt _ (NeZero.pos L)⟩ =
      (2 * B * j_dir + 2 * L - r % L + t) % L := by
  unfold shiftedCoord
  dsimp only
  have hsB : s_dir.val * B ≤ L := by
    have hs : s_dir.val ≤ 1 := Nat.lt_succ_iff.mp s_dir.isLt
    calc s_dir.val * B ≤ 1 * B := Nat.mul_le_mul_right B hs
      _ = B := one_mul B
      _ ≤ L := hBL
  have hrL : r % L < L := Nat.mod_lt r (NeZero.pos L)
  rw [Nat.mod_add_mod]
  congr 1
  omega

/-- **Exact Block Containment in `centeredCollarSites1D`:**
For `B ≥ 4`, `m ≥ 1`, `L = 2 * m * B`, and ANY `r < L`, EVERY site `x` belonging to block
`inBlock1D L B m s_dir j x` lies inside `centeredCollarSites1D L B s_dir j.val r` (specifically
at index `t = r + (shiftedCoord L B s_dir x - 2 * B * j.val) ∈ [r, r + 2*B - 2)`), with
the full stride-cell bounds. The active interval ends two sites before the stride cell ends. -/
theorem inBlock1D_mem_centeredCollarSites1D {L B m : ℕ} [NeZero L]
    (hB : 4 ≤ B) (hm : 1 ≤ m) (hL : L = 2 * m * B)
    (s_dir : Fin 2) (j : Fin m) {r : ℕ} (hr : r < L)
    {x : Fin L} (hx : inBlock1D L B m s_dir j x) :
    x ∈ centeredCollarSites1D L B s_dir j.val r := by
  have hBL : B ≤ L := by
    rw [hL]
    calc B = 1 * 1 * B := by ring
      _ ≤ 2 * m * B := Nat.mul_le_mul_right B (by omega)
  have hsc_lt : shiftedCoord L B s_dir x < L := Nat.mod_lt _ (NeZero.pos L)
  have hdiv : shiftedCoord L B s_dir x / (2 * B) = j.val := hx.1
  have hmod : shiftedCoord L B s_dir x % (2 * B) < 2 * B - 2 := hx.2
  set u := shiftedCoord L B s_dir x % (2 * B)
  have hsc_eq : shiftedCoord L B s_dir x = 2 * B * j.val + u := by
    have hdm := Nat.div_add_mod (shiftedCoord L B s_dir x) (2 * B)
    rw [hdiv] at hdm
    exact hdm.symm
  unfold centeredCollarSites1D
  rw [Finset.mem_image]
  refine ⟨r + u, Finset.mem_range.mpr (by omega), ?_⟩
  -- Compare `x` and `y` via `shiftedCoord L B s_dir` (which is injective on `Fin L`)
  set y : Fin L := ⟨(2 * B * j.val + 2 * L - s_dir.val * B - r % L + (r + u)) % L,
    Nat.mod_lt _ (NeZero.pos L)⟩
  have hsy : shiftedCoord L B s_dir y = shiftedCoord L B s_dir x := by
    rw [shiftedCoord_centeredCollarSite hBL s_dir j.val r (r + u), Nat.mod_eq_of_lt hr]
    have hsum : 2 * B * j.val + 2 * L - r + (r + u) = (2 * B * j.val + u) + 2 * L := by omega
    rw [hsum, Nat.add_mul_mod_self_right, ← hsc_eq, Nat.mod_eq_of_lt hsc_lt]
  -- Injectivity of `x ↦ (x.val + s_dir.val * B) % L` on `Fin L`
  have hsB : s_dir.val * B ≤ L := by
    have hs : s_dir.val ≤ 1 := Nat.lt_succ_iff.mp s_dir.isLt
    calc s_dir.val * B ≤ 1 * B := Nat.mul_le_mul_right B hs
      _ = B := one_mul B
      _ ≤ L := hBL
  apply Fin.ext
  have hxy_mod : (y.val + s_dir.val * B) % L = (x.val + s_dir.val * B) % L := hsy
  have hy_lt : y.val < L := y.isLt
  have hx_lt : x.val < L := x.isLt
  by_cases hyb : y.val + s_dir.val * B < L <;> by_cases hxb : x.val + s_dir.val * B < L
  · rw [Nat.mod_eq_of_lt hyb, Nat.mod_eq_of_lt hxb] at hxy_mod; omega
  · have h1 : (x.val + s_dir.val * B) % L = x.val + s_dir.val * B - L := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt hyb, h1] at hxy_mod
    omega
  · have h1 : (y.val + s_dir.val * B) % L = y.val + s_dir.val * B - L := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.mod_eq_of_lt hxb] at hxy_mod
    omega
  · have h1 : (y.val + s_dir.val * B) % L = y.val + s_dir.val * B - L := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h2 : (x.val + s_dir.val * B) % L = x.val + s_dir.val * B - L := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2] at hxy_mod
    omega

/-- All exterior plaquettes whose base site lies in the centered 3D collar around RS-2 block `j`
with margin `r` around the full stride cell. -/
def centeredCollarExteriorPlaqs (L B m : ℕ) [NeZero L] (s : ShiftClass)
    (j : Fin m × Fin m × Fin m) (r : ℕ) : Finset (spatialTorus3D L).Plaq :=
  let sx := centeredCollarSites1D L B s.1 j.1.val r
  let sy := centeredCollarSites1D L B s.2.1 j.2.1.val r
  let sz := centeredCollarSites1D L B s.2.2 j.2.2.val r
  ((sx ×ˢ (sy ×ˢ sz)) ×ˢ (Finset.univ : Finset (Fin 3))).filter fun q =>
    ∀ k : Fin 4, plaqEdge (spatialTorus3D L) q k ∉ activeBlockEdges L B m s

lemma centeredCollarExteriorPlaqs_exterior (L B m : ℕ) [NeZero L] (s : ShiftClass)
    (j : Fin m × Fin m × Fin m) (r : ℕ) :
    ∀ q ∈ (centeredCollarExteriorPlaqs L B m s j r : Set (spatialTorus3D L).Plaq),
      ∀ k : Fin 4, plaqEdge (spatialTorus3D L) q k ∉ activeBlockEdges L B m s := by
  intro q hq
  simp only [Finset.mem_coe, centeredCollarExteriorPlaqs, Finset.mem_filter] at hq
  exact hq.2

/-- **Exact `(B, r)`-Dependent Plaquette Count (Independent of `m` and `L`):**
`|(centeredCollarExteriorPlaqs L B m s j r)| ≤ 3 * (2 * B + 2 * r) ^ 3`. -/
theorem centeredCollarExteriorPlaqs_card_le (L B m : ℕ) [NeZero L] (s : ShiftClass)
    (j : Fin m × Fin m × Fin m) (r : ℕ) :
    (centeredCollarExteriorPlaqs L B m s j r).card ≤ 3 * (2 * B + 2 * r) ^ 3 := by
  unfold centeredCollarExteriorPlaqs
  refine (Finset.card_filter_le _ _).trans ?_
  change (((centeredCollarSites1D L B s.1 j.1.val r ×ˢ
      (centeredCollarSites1D L B s.2.1 j.2.1.val r ×ˢ
        centeredCollarSites1D L B s.2.2 j.2.2.val r)) ×ˢ
      (Finset.univ : Finset (Fin 3))).card) ≤ 3 * (2 * B + 2 * r) ^ 3
  rw [Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_univ,
    Fintype.card_fin]
  have hx := centeredCollarSites1D_card_le L B s.1 j.1.val r
  have hy := centeredCollarSites1D_card_le L B s.2.1 j.2.1.val r
  have hz := centeredCollarSites1D_card_le L B s.2.2 j.2.2.val r
  have hprod : (centeredCollarSites1D L B s.1 j.1.val r).card *
      ((centeredCollarSites1D L B s.2.1 j.2.1.val r).card *
        (centeredCollarSites1D L B s.2.2 j.2.2.val r).card) ≤ (2 * B + 2 * r) ^ 3 := by
    calc (centeredCollarSites1D L B s.1 j.1.val r).card *
          ((centeredCollarSites1D L B s.2.1 j.2.1.val r).card *
            (centeredCollarSites1D L B s.2.2 j.2.2.val r).card)
        ≤ (2 * B + 2 * r) * ((2 * B + 2 * r) * (2 * B + 2 * r)) :=
          Nat.mul_le_mul hx (Nat.mul_le_mul hy hz)
      _ = (2 * B + 2 * r) ^ 3 := by ring
  calc (centeredCollarSites1D L B s.1 j.1.val r).card *
        ((centeredCollarSites1D L B s.2.1 j.2.1.val r).card *
          (centeredCollarSites1D L B s.2.2 j.2.2.val r).card) * 3
      ≤ (2 * B + 2 * r) ^ 3 * 3 := Nat.mul_le_mul_right 3 hprod
    _ = 3 * (2 * B + 2 * r) ^ 3 := Nat.mul_comm _ _

/-- Exact `exteriorSigma L B m s`-measurability of the centered-collar good event. -/
theorem measurableSet_centeredCollarGoodExterior (L B m : ℕ) [NeZero L] (ε : ℝ) (s : ShiftClass)
    (j : Fin m × Fin m × Fin m) (r : ℕ) :
    MeasurableSet[exteriorSigma L B m s]
      (wilsonPlaqSetGoodExterior L
        (centeredCollarExteriorPlaqs L B m s j r : Set (spatialTorus3D L).Plaq) ε) :=
  measurableSet_wilsonPlaqSetGoodExterior L B m ε s (centeredCollarExteriorPlaqs_exterior L B m s j r)

end CenteredCollarGeometry

-- ============================================================================
-- Section 3: Actual Stationary-Law Positivity Test on Localized Shells
-- ============================================================================

section StationaryLawLocalShellTest

private lemma continuous_plaqHolonomy_local (S : SpatialSlice) (p : S.Plaq) :
    Continuous (fun U : SpatialConfig S => plaqHolonomy S U p) := by
  unfold plaqHolonomy
  exact (((continuous_apply (S.p0 p)).mul (continuous_apply (S.p1 p))).mul
    (continuous_inv.comp (continuous_apply (S.p2 p)))).mul
    (continuous_inv.comp (continuous_apply (S.p3 p)))

private lemma halfReTr_one_eq_one : halfReTr (1 : SU2Mat) = 1 := by
  unfold halfReTr
  change (Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 = 1
  simp [Matrix.trace, Matrix.diag]

/-- **Actual Stationary-Law Strict Positivity for ANY Finite Local Shell `Q`:**
For EVERY `L` (`[NeZero L]`), EVERY coupling `β : ℝ`, EVERY Wilson principal eigenpair `E`,
EVERY `ε > 0`, and EVERY plaquette set `Q` (in particular `centeredCollarExteriorPlaqs`),
  `0 < (groundStateMeasure E).real (wilsonPlaqSetGoodSlice L Q ε)`.
Proof: the open strict-inequality set `O := ⋂ q ∈ Q, {U | 1 - halfReTr (plaqHolonomy U q) < ε}`
is nonempty (contains `U ≡ 1`), hence `sliceHaar O > 0`, and `groundStateMeasure E` has density
`E.ψ0 U ^ 2 ≥ E.m_ψ ^ 2 > 0` w.r.t. `sliceHaar`. -/
theorem groundStateMeasure_wilsonPlaqSetGoodSlice_pos {L : ℕ} [NeZero L]
    {β ε : ℝ} (hε : 0 < ε) (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Q : Set (spatialTorus3D L).Plaq) :
    0 < (groundStateMeasure E).real (wilsonPlaqSetGoodSlice L Q ε) := by
  let O : Set (SpatialConfig (spatialTorus3D L)) :=
    ⋂ q ∈ Q, {U | 1 - halfReTr (plaqHolonomy (spatialTorus3D L) U q) < ε}
  have hO_open : IsOpen O := by
    refine Set.Finite.isOpen_biInter (Set.toFinite Q) fun q _ => ?_
    have hc : Continuous (fun U : SpatialConfig (spatialTorus3D L) =>
        1 - halfReTr (plaqHolonomy (spatialTorus3D L) U q)) :=
      continuous_const.sub (continuous_halfReTr.comp (continuous_plaqHolonomy_local (spatialTorus3D L) q))
    exact isOpen_lt hc continuous_const
  have h1_mem : (fun _ : (spatialTorus3D L).Edge => (1 : SU2Mat)) ∈ O := by
    simp only [O, Set.mem_iInter, Set.mem_setOf_eq]
    intro q _
    have hhol1 : plaqHolonomy (spatialTorus3D L) (fun _ => (1 : SU2Mat)) q = 1 := by
      unfold plaqHolonomy; simp
    rw [hhol1, halfReTr_one_eq_one]; linarith
  have hO_pos : 0 < sliceHaar (spatialTorus3D L) O :=
    hO_open.measure_pos (sliceHaar (spatialTorus3D L)) ⟨_, h1_mem⟩
  have hO_sub : O ⊆ wilsonPlaqSetGoodSlice L Q ε := by
    intro U hU q hq
    simp only [O, Set.mem_iInter, Set.mem_setOf_eq] at hU
    exact (hU q hq).le
  have hO_meas : MeasurableSet O := hO_open.measurableSet
  -- Lower bound `(groundStateMeasure E) O ≥ ENNReal.ofReal (E.m_ψ ^ 2) * sliceHaar O > 0`
  have hgs_O : ENNReal.ofReal (E.m_ψ ^ 2) * sliceHaar (spatialTorus3D L) O ≤
      groundStateMeasure E O := by
    unfold groundStateMeasure
    rw [withDensity_apply _ hO_meas, ← setLIntegral_const]
    refine setLIntegral_mono' hO_meas fun U _ => ?_
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ E.m_ψ_pos.le (E.ψ0_lower U) 2)
  have hgs_pos : 0 < groundStateMeasure E (wilsonPlaqSetGoodSlice L Q ε) :=
    lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sq_pos_of_pos E.m_ψ_pos)).ne' hO_pos.ne')
      (hgs_O.trans (measure_mono hO_sub))
  exact ENNReal.toReal_pos hgs_pos.ne' (measure_ne_top _ _)

/-- Three-slice law strict positivity for ANY local shell `Q` (in particular
`centeredCollarExteriorPlaqs L B m s j r`). -/
theorem threeSliceLaw_wilsonPlaqSetGoodExterior_pos {L : ℕ} [NeZero L]
    {β ε : ℝ} (hε : 0 < ε) (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Q : Set (spatialTorus3D L).Plaq) :
    0 < (threeSliceLaw E).real (wilsonPlaqSetGoodExterior L Q ε) := by
  have hG_meas : MeasurableSet (wilsonPlaqSetGoodSlice L Q ε) := by
    have hset : wilsonPlaqSetGoodSlice L Q ε =
        ⋂ q ∈ Q, {U | 1 - halfReTr (plaqHolonomy (spatialTorus3D L) U q) ≤ ε} := by
      ext U; simp [wilsonPlaqSetGoodSlice]
    rw [hset]
    refine MeasurableSet.biInter (Set.to_countable Q) fun q _ => ?_
    have hc : Continuous (fun U : SpatialConfig (spatialTorus3D L) =>
        1 - halfReTr (plaqHolonomy (spatialTorus3D L) U q)) :=
      continuous_const.sub (continuous_halfReTr.comp (continuous_plaqHolonomy_local (spatialTorus3D L) q))
    exact (isClosed_le hc continuous_const).measurableSet
  have heq : (threeSliceLaw E).real (wilsonPlaqSetGoodExterior L Q ε) =
      (groundStateMeasure E).real (wilsonPlaqSetGoodSlice L Q ε) := by
    let gObs : MathIR.YM.OsterwalderSeiler.BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)) :=
      ⟨(wilsonPlaqSetGoodSlice L Q ε).indicator (fun _ => (1 : ℝ)),
        measurable_const.indicator hG_meas,
        ⟨1, fun U => by
          by_cases h : U ∈ wilsonPlaqSetGoodSlice L Q ε
          · simp [Set.indicator_of_mem h]
          · simp [Set.indicator_of_notMem h]⟩⟩
    have hm0 := (vacuumThreeSliceLaw_threeSliceLaw E).marg_0 gObs
    have hL_eq : (threeSliceLaw E).real (wilsonPlaqSetGoodExterior L Q ε) =
        ∫ ω, gObs (Y0 ω) ∂(threeSliceLaw E) := by
      rw [wilsonPlaqSetGoodExterior_eq_preimage, ← mul_one ((threeSliceLaw E).real _),
        ← smul_eq_mul, ← setIntegral_const,
        ← integral_indicator ((vacuumThreeSliceLaw_threeSliceLaw E).meas_0 hG_meas)]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      by_cases h : Y0 ω ∈ wilsonPlaqSetGoodSlice L Q ε
      · change (Y0 ⁻¹' wilsonPlaqSetGoodSlice L Q ε).indicator (fun _ => (1 : ℝ)) ω =
          (wilsonPlaqSetGoodSlice L Q ε).indicator (fun _ => (1 : ℝ)) (Y0 ω)
        simp [h]
      · change (Y0 ⁻¹' wilsonPlaqSetGoodSlice L Q ε).indicator (fun _ => (1 : ℝ)) ω =
          (wilsonPlaqSetGoodSlice L Q ε).indicator (fun _ => (1 : ℝ)) (Y0 ω)
        simp [h]
    have hR_eq : (groundStateMeasure E).real (wilsonPlaqSetGoodSlice L Q ε) =
        ∫ U, gObs U ∂(groundStateMeasure E) := by
      rw [← mul_one ((groundStateMeasure E).real _), ← smul_eq_mul, ← setIntegral_const,
        ← integral_indicator hG_meas]
      rfl
    rw [hL_eq, hR_eq, hm0]
  rw [heq]
  exact groundStateMeasure_wilsonPlaqSetGoodSlice_pos hε E Q

/-- Concrete instantiation of stationary-law strict positivity on the centered collar
`centeredCollarExteriorPlaqs L B m s j r`. -/
theorem threeSliceLaw_centeredCollarGoodExterior_pos {L B m : ℕ} [NeZero L]
    {β ε : ℝ} (hε : 0 < ε) (E : PrincipalEigenpair (spatialTorus3D L) β)
    (s : ShiftClass) (j : Fin m × Fin m × Fin m) (r : ℕ) :
    0 < (threeSliceLaw E).real
      (wilsonPlaqSetGoodExterior L
        (centeredCollarExteriorPlaqs L B m s j r : Set (spatialTorus3D L).Plaq) ε) :=
  threeSliceLaw_wilsonPlaqSetGoodExterior_pos hε E _

end StationaryLawLocalShellTest

end MathIR.YM.SU2ActualKilledLambdaAndCenteredCollar

#print axioms MathIR.YM.SU2ActualKilledLambdaAndCenteredCollar.actual_killedIndicatorUpperBound_of_bad_pos
#print axioms MathIR.YM.SU2ActualKilledLambdaAndCenteredCollar.eventually_bad_slice_pos_along_afTrajectory
#print axioms MathIR.YM.SU2ActualKilledLambdaAndCenteredCollar.actual_killedLambdaK_div_afSpacing_pow_tendsto_zero
#print axioms MathIR.YM.SU2ActualKilledLambdaAndCenteredCollar.not_exists_actual_killedLambdaK_ge_const_mul_afSpacing_pow
#print axioms MathIR.YM.SU2ActualKilledLambdaAndCenteredCollar.inBlock1D_mem_centeredCollarSites1D
#print axioms MathIR.YM.SU2ActualKilledLambdaAndCenteredCollar.centeredCollarExteriorPlaqs_card_le
#print axioms MathIR.YM.SU2ActualKilledLambdaAndCenteredCollar.measurableSet_centeredCollarGoodExterior
#print axioms MathIR.YM.SU2ActualKilledLambdaAndCenteredCollar.groundStateMeasure_wilsonPlaqSetGoodSlice_pos
#print axioms MathIR.YM.SU2ActualKilledLambdaAndCenteredCollar.threeSliceLaw_wilsonPlaqSetGoodExterior_pos
#print axioms MathIR.YM.SU2ActualKilledLambdaAndCenteredCollar.threeSliceLaw_centeredCollarGoodExterior_pos
