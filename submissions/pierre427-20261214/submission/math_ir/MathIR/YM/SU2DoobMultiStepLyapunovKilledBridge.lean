/-
  MathIR/YM/SU2DoobMultiStepLyapunovKilledBridge.lean

  Multi-Step 1-Slice Doob Survival to 3-Slice `killedLambdaK` Lower Bound via
  Positive Superharmonic Lyapunov Lift (Bypassing `K = (S + S*)/2` Backtracking &
  Non-Markov Middle-Coordinate Obstructions)

  Status: kernel-checked exploratory_research module
  (`2026-12-02`; `leanprover/lean4:v4.32.0`, targeted Mathlib imports only, zero `sorry`, zero
  `admit`, zero `axiom`, zero `native_decide`, zero warnings, standard axioms
  `[propext, Classical.choice, Quot.sound]`).

  Mathematical content (dispatch item `seq 3874`):
  Under the symmetrized three-slice path-shift operator `K = (S + S*) / 2`, the middle coordinate
  `Y0` is NOT Markov with kernel `P`, and immediate backtracking (`S* ∘ S` rerandomizes the new
  left endpoint while returning the middle coordinate to `U₀`) prevents a naive `t`-step Doob
  occupancy bound from directly bounding `K_B^t 1` (the pure-forward branch `S^t` alone carries
  weight `2^{-t}`, which is exponentially small at `t = O(1/a)`).

  This module solves that obstruction cleanly by a 3-stage positive superharmonic Lyapunov lift
  with ZERO Markov assumption on `Y0` under `K`:
  1. **1-slice killed Doob operator `killedDoobP E B_slice hBs` & resolvent `doobResolventH`:**
     Given ANY `t ≥ 1`, `0 < q < 1`, and a `t`-step 1-slice Doob survival bound
     `∀ U, killedDoobPPow E B_slice hBs t (indObs B_slice hBs) U ≤ 1 - q`, set `r := (1 - q)^(1/t)`
     and `h := ∑_{k < t} r^{-k} P_B^k 1`. We prove `1 ≤ h` on `B_slice` and exact telescoping
     `P_B h ≤ r · h` pointwise.
  2. **3-slice superharmonic lift `lyapunovLift3` (handles immediate backtracking identically):**
     Set `ℓ := liftedEigenval r = (r + √(r² + 8)) / 4` (satisfying `2ℓ² = 1 + ℓ r`) and
     `F_B(u₋, u₀, u₊) := 1_{B_slice}(u₀) · (h(u₀) + ℓ · (h(u₋) + h(u₊)))`.
     We prove `1 ≤ F_B` on `B := Y0 ⁻¹' B_slice` and pointwise `K_B F_B ≤ ℓ · F_B` everywhere.
  3. **Positive-test-function Schur variational bound & `O(1/a)` order-`a` corollary:**
     From `K_B F_B ≤ ℓ · F_B` (`1 ≤ F_B` on `B`), we prove `⟨G, K_B G⟩ ≤ ℓ ‖G‖₂²` for every `G`
     supported on `B`, yielding:
       `q / (4 * t) ≤ (1 - (1 - q) ^ (1 / t)) / 4 ≤ 1 - ℓ ≤ killedLambdaK E (Y0 ⁻¹' B_slice)`.
     In particular, if `t ≤ C_t / a` and `P_B^t 1 ≤ 1 - q₀` (`q₀ ∈ (0, 1)`), then
       `(q₀ / (4 * C_t)) * a ≤ killedLambdaK E (Y0 ⁻¹' B_slice)`,
     with universal constant factor `4` independent of `(t, L, β, B_blk, r, ε)`. This isolates
     the single smallest remaining Wilson-law estimate: a cutoff-uniform `O(1/a)`-step 1-slice
     Doob escape bound `sup_{U ∈ B_slice} (P_B^t 1)(U) ≤ 1 - q₀` on the local centered collar.
-/

import MathIR.YM.SU2KilledSurvivalToVariationalBridge

open scoped BigOperators NNReal ENNReal
open MeasureTheory Filter Topology
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.SU2ThreeSliceBadExteriorVariance
open MathIR.YM.SU2WilsonBadExteriorEscape
open MathIR.YM.SU2ThreeSlicePathShiftKilledBridge
open MathIR.YM.SU2KilledSurvivalToVariational

namespace MathIR.YM.SU2DoobMultiStepLyapunovKilled

noncomputable section

variable {L : ℕ} [NeZero L] {β : ℝ}

private abbrev Cfg (L : ℕ) [NeZero L] := SpatialConfig (spatialTorus3D L)
private abbrev Cfg3 (L : ℕ) [NeZero L] := ThreeSliceConfig (spatialTorus3D L)

-- ============================================================================
-- Section 1: 1-Slice Killed Doob Operator `P_B` & Superharmonic Resolvent `h`
-- ============================================================================

section KilledDoobResolvent

/-- 1-slice killed Doob Markov operator `P_B f := 1_{B_slice} · P(1_{B_slice} · f)`. -/
def killedDoobP (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B_slice : Set (Cfg L)) (hBs : MeasurableSet B_slice)
    (f : BoundedMeasurableObs (Cfg L)) : BoundedMeasurableObs (Cfg L) :=
  indObs B_slice hBs * doobMarkovOp E (indObs B_slice hBs * f)

/-- Iterates `P_B^k` (`k = 0` is `1_{B_slice} · f`; `k + 1` applies `P_B`). -/
def killedDoobPPow (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B_slice : Set (Cfg L)) (hBs : MeasurableSet B_slice) :
    ℕ → BoundedMeasurableObs (Cfg L) → BoundedMeasurableObs (Cfg L)
  | 0, f => indObs B_slice hBs * f
  | k + 1, f => killedDoobP E B_slice hBs (killedDoobPPow E B_slice hBs k f)

lemma indObs_mul_indObs (B_slice : Set (Cfg L)) (hBs : MeasurableSet B_slice) :
    indObs B_slice hBs * indObs B_slice hBs = indObs B_slice hBs := by
  ext U; by_cases h : U ∈ B_slice <;> simp [indObs_apply, h]

lemma killedDoobP_supp (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B_slice : Set (Cfg L)) (hBs : MeasurableSet B_slice)
    (f : BoundedMeasurableObs (Cfg L)) {U : Cfg L} (hU : U ∉ B_slice) :
    killedDoobP E B_slice hBs f U = 0 := by
  change indObs B_slice hBs U * doobMarkovOp E (indObs B_slice hBs * f) U = 0
  simp [indObs_apply, hU]

lemma killedDoobP_nonneg (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B_slice : Set (Cfg L)) (hBs : MeasurableSet B_slice)
    {f : BoundedMeasurableObs (Cfg L)} (hf : ∀ U, 0 ≤ f U) (U : Cfg L) :
    0 ≤ killedDoobP E B_slice hBs f U := by
  change 0 ≤ indObs B_slice hBs U * doobMarkovOp E (indObs B_slice hBs * f) U
  refine mul_nonneg (indObs_nonneg B_slice hBs U) (doobMarkovOp_nonneg E ?_ U)
  intro V
  change 0 ≤ indObs B_slice hBs V * f V
  exact mul_nonneg (indObs_nonneg B_slice hBs V) (hf V)

lemma killedDoobPPow_nonneg (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B_slice : Set (Cfg L)) (hBs : MeasurableSet B_slice) :
    ∀ k {f : BoundedMeasurableObs (Cfg L)}, (∀ U, 0 ≤ f U) →
      ∀ U, 0 ≤ killedDoobPPow E B_slice hBs k f U
  | 0, _, hf, U => mul_nonneg (indObs_nonneg B_slice hBs U) (hf U)
  | k + 1, _, hf, U => killedDoobP_nonneg E B_slice hBs (killedDoobPPow_nonneg E B_slice hBs k hf) U

lemma killedDoobPPow_supp (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B_slice : Set (Cfg L)) (hBs : MeasurableSet B_slice) :
    ∀ k (f : BoundedMeasurableObs (Cfg L)) {U : Cfg L}, U ∉ B_slice →
      killedDoobPPow E B_slice hBs k f U = 0
  | 0, f, U, hU => by change indObs B_slice hBs U * f U = 0; simp [indObs_apply, hU]
  | k + 1, f, U, hU => killedDoobP_supp E B_slice hBs _ hU

lemma killedDoobP_add (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B_slice : Set (Cfg L)) (hBs : MeasurableSet B_slice)
    (f g : BoundedMeasurableObs (Cfg L)) :
    killedDoobP E B_slice hBs (f + g) =
      killedDoobP E B_slice hBs f + killedDoobP E B_slice hBs g := by
  have h1 : indObs B_slice hBs * (f + g) = indObs B_slice hBs * f + indObs B_slice hBs * g := by
    ext U; change indObs B_slice hBs U * (f U + g U) = indObs B_slice hBs U * f U + indObs B_slice hBs U * g U; ring
  ext U
  unfold killedDoobP
  rw [h1, map_add]
  change indObs B_slice hBs U * (doobMarkovOp E (indObs B_slice hBs * f) U +
      doobMarkovOp E (indObs B_slice hBs * g) U) =
    indObs B_slice hBs U * doobMarkovOp E (indObs B_slice hBs * f) U +
      indObs B_slice hBs U * doobMarkovOp E (indObs B_slice hBs * g) U
  ring

lemma killedDoobP_smul (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B_slice : Set (Cfg L)) (hBs : MeasurableSet B_slice)
    (c : ℝ) (f : BoundedMeasurableObs (Cfg L)) :
    killedDoobP E B_slice hBs (c • f) = c • killedDoobP E B_slice hBs f := by
  have h1 : indObs B_slice hBs * (c • f) = c • (indObs B_slice hBs * f) := by
    ext U; change indObs B_slice hBs U * (c * f U) = c * (indObs B_slice hBs U * f U); ring
  ext U
  unfold killedDoobP
  rw [h1, map_smul]
  change indObs B_slice hBs U * (c * doobMarkovOp E (indObs B_slice hBs * f) U) =
    c * (indObs B_slice hBs U * doobMarkovOp E (indObs B_slice hBs * f) U)
  ring

/-- Finite-horizon exponential resolvent `h_t = ∑_{k=0}^{t-1} r^{-k} P_B^k (1_{B_slice})`. -/
def doobResolventH (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B_slice : Set (Cfg L)) (hBs : MeasurableSet B_slice) (r : ℝ) :
    ℕ → BoundedMeasurableObs (Cfg L)
  | 0 => 0
  | k + 1 => doobResolventH E B_slice hBs r k +
      (r ^ k)⁻¹ • killedDoobPPow E B_slice hBs k (indObs B_slice hBs)

lemma doobResolventH_supp (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B_slice : Set (Cfg L)) (hBs : MeasurableSet B_slice) (r : ℝ) :
    ∀ t {U : Cfg L}, U ∉ B_slice → doobResolventH E B_slice hBs r t U = 0
  | 0, _, _ => rfl
  | k + 1, U, hU => by
      change doobResolventH E B_slice hBs r k U +
        (r ^ k)⁻¹ * killedDoobPPow E B_slice hBs k (indObs B_slice hBs) U = 0
      rw [doobResolventH_supp E B_slice hBs r k hU, killedDoobPPow_supp E B_slice hBs k _ hU]
      ring

lemma doobResolventH_nonneg (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B_slice : Set (Cfg L)) (hBs : MeasurableSet B_slice) {r : ℝ} (hr : 0 < r) :
    ∀ t (U : Cfg L), 0 ≤ doobResolventH E B_slice hBs r t U
  | 0, _ => le_rfl
  | k + 1, U => by
      change 0 ≤ doobResolventH E B_slice hBs r k U +
        (r ^ k)⁻¹ * killedDoobPPow E B_slice hBs k (indObs B_slice hBs) U
      exact add_nonneg (doobResolventH_nonneg E B_slice hBs hr k U)
        (mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.le k))
          (killedDoobPPow_nonneg E B_slice hBs k (indObs_nonneg B_slice hBs) U))

lemma one_le_doobResolventH (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B_slice : Set (Cfg L)) (hBs : MeasurableSet B_slice) {r : ℝ} (hr : 0 < r) :
    ∀ {t : ℕ}, 1 ≤ t → ∀ {U : Cfg L}, U ∈ B_slice →
      1 ≤ doobResolventH E B_slice hBs r t U
  | 0, ht, _, _ => by omega
  | 1, _, U, hU => by
      change 1 ≤ (0 : ℝ) + (r ^ 0)⁻¹ * (indObs B_slice hBs U * indObs B_slice hBs U)
      simp [indObs_apply, hU]
  | k + 2, _, U, hU => by
      have hprev := one_le_doobResolventH E B_slice hBs hr (by omega : 1 ≤ k + 1) hU
      have hterm : 0 ≤ (r ^ (k + 1))⁻¹ *
          killedDoobPPow E B_slice hBs (k + 1) (indObs B_slice hBs) U :=
        mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.le (k + 1)))
          (killedDoobPPow_nonneg E B_slice hBs (k + 1) (indObs_nonneg B_slice hBs) U)
      change 1 ≤ doobResolventH E B_slice hBs r (k + 1) U +
        (r ^ (k + 1))⁻¹ * killedDoobPPow E B_slice hBs (k + 1) (indObs B_slice hBs) U
      linarith

/-- Exact telescoping identity for `killedDoobP` acting on `doobResolventH`:
for `t ≥ 1` and `r > 0`,
`P_B(h_t)(U) = r * (h_t(U) - 1_{B_slice}(U) + r^{-t} * (P_B^t 1_{B_slice})(U))`. -/
lemma killedDoobP_doobResolventH_eq (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B_slice : Set (Cfg L)) (hBs : MeasurableSet B_slice) {r : ℝ} (hr : 0 < r) :
    ∀ {t : ℕ}, 1 ≤ t → ∀ U : Cfg L,
      killedDoobP E B_slice hBs (doobResolventH E B_slice hBs r t) U =
        r * (doobResolventH E B_slice hBs r t U - indObs B_slice hBs U +
          (r ^ t)⁻¹ * killedDoobPPow E B_slice hBs t (indObs B_slice hBs) U)
  | 0, ht, _ => by omega
  | 1, _, U => by
      have h1 : doobResolventH E B_slice hBs r 1 = indObs B_slice hBs := by
        ext V
        change (0 : ℝ) + (r ^ 0)⁻¹ * (indObs B_slice hBs V * indObs B_slice hBs V) = indObs B_slice hBs V
        by_cases hV : V ∈ B_slice <;> simp [indObs_apply, hV]
      have hP1 : killedDoobPPow E B_slice hBs 1 (indObs B_slice hBs) =
          killedDoobP E B_slice hBs (indObs B_slice hBs) := by
        simp only [killedDoobPPow, indObs_mul_indObs]
      rw [h1, hP1, pow_one]
      have hrne : r ≠ 0 := hr.ne'
      field_simp [hrne]
      ring
  | k + 2, _, U => by
      have ih := killedDoobP_doobResolventH_eq E B_slice hBs hr (by omega : 1 ≤ k + 1) U
      have hsplit : killedDoobP E B_slice hBs (doobResolventH E B_slice hBs r (k + 2)) U =
          killedDoobP E B_slice hBs (doobResolventH E B_slice hBs r (k + 1)) U +
            (r ^ (k + 1))⁻¹ * killedDoobPPow E B_slice hBs (k + 2) (indObs B_slice hBs) U := by
        change killedDoobP E B_slice hBs
          (doobResolventH E B_slice hBs r (k + 1) +
            (r ^ (k + 1))⁻¹ • killedDoobPPow E B_slice hBs (k + 1) (indObs B_slice hBs)) U = _
        rw [killedDoobP_add, killedDoobP_smul]
        rfl
      rw [hsplit, ih]
      change r * (doobResolventH E B_slice hBs r (k + 1) U - indObs B_slice hBs U +
            (r ^ (k + 1))⁻¹ * killedDoobPPow E B_slice hBs (k + 1) (indObs B_slice hBs) U) +
          (r ^ (k + 1))⁻¹ * killedDoobPPow E B_slice hBs (k + 2) (indObs B_slice hBs) U =
        r * ((doobResolventH E B_slice hBs r (k + 1) U +
            (r ^ (k + 1))⁻¹ * killedDoobPPow E B_slice hBs (k + 1) (indObs B_slice hBs) U) -
          indObs B_slice hBs U +
          (r ^ (k + 2))⁻¹ * killedDoobPPow E B_slice hBs (k + 2) (indObs B_slice hBs) U)
      have hrne : r ≠ 0 := hr.ne'
      have hpow : r * (r ^ (k + 2))⁻¹ = (r ^ (k + 1))⁻¹ := by
        rw [pow_succ, mul_inv]; field_simp [hrne]
      linear_combination
        killedDoobPPow E B_slice hBs (k + 2) (indObs B_slice hBs) U * hpow.symm

/-- **1-Slice Superharmonic Inequality from `t`-Step Doob Survival:**
If `t ≥ 1`, `0 < r`, and `∀ U, killedDoobPPow E B_slice hBs t (indObs B_slice hBs) U ≤ r ^ t`,
then `∀ U, killedDoobP E B_slice hBs (doobResolventH E B_slice hBs r t) U ≤ r * doobResolventH E B_slice hBs r t U`. -/
theorem killedDoobP_doobResolventH_le (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B_slice : Set (Cfg L)) (hBs : MeasurableSet B_slice)
    {t : ℕ} (ht : 1 ≤ t) {r : ℝ} (hr : 0 < r)
    (hsurv : ∀ U, killedDoobPPow E B_slice hBs t (indObs B_slice hBs) U ≤ r ^ t) (U : Cfg L) :
    killedDoobP E B_slice hBs (doobResolventH E B_slice hBs r t) U ≤
      r * doobResolventH E B_slice hBs r t U := by
  by_cases hU : U ∈ B_slice
  · rw [killedDoobP_doobResolventH_eq E B_slice hBs hr ht U]
    have h1 : indObs B_slice hBs U = 1 := by simp [indObs_apply, hU]
    have h2 : (r ^ t)⁻¹ * killedDoobPPow E B_slice hBs t (indObs B_slice hBs) U ≤ 1 := by
      calc (r ^ t)⁻¹ * killedDoobPPow E B_slice hBs t (indObs B_slice hBs) U
          ≤ (r ^ t)⁻¹ * r ^ t := mul_le_mul_of_nonneg_left (hsurv U) (inv_nonneg.mpr (pow_nonneg hr.le t))
        _ = 1 := inv_mul_cancel₀ (pow_ne_zero t hr.ne')
    rw [h1]
    nlinarith
  · rw [killedDoobP_supp E B_slice hBs _ hU, doobResolventH_supp E B_slice hBs r t hU, mul_zero]

end KilledDoobResolvent

-- ============================================================================
-- Section 2: 3-Slice Superharmonic Lyapunov Lift `F_B` (Absorbing Backtracking)
-- ============================================================================

section ThreeSliceLyapunovLift

/-- 3-slice positive superharmonic lift of a 1-slice function `h` supported on `B_slice`:
`F_B(u₋, u₀, u₊) := 1_{B_slice}(u₀) · (h(u₀) + ℓ · (h(u₋) + h(u₊)))`. -/
def lyapunovLift3 (B_slice : Set (Cfg L)) (hBs : MeasurableSet B_slice)
    (h : BoundedMeasurableObs (Cfg L)) (ℓ : ℝ) : BoundedMeasurableObs (Cfg3 L) where
  toFun p := B_slice.indicator (fun u₀ => h u₀ + ℓ * (h p.1.1 + h p.2)) p.1.2
  measurable' := by
    have m_m : Measurable (fun p : Cfg3 L => p.1.1) := measurable_fst.comp measurable_fst
    have m_0 : Measurable (fun p : Cfg3 L => p.1.2) := measurable_snd.comp measurable_fst
    have m_p : Measurable (fun p : Cfg3 L => p.2) := measurable_snd
    have hB : MeasurableSet (Y0 ⁻¹' B_slice) := m_0 hBs
    have hrew : (fun p : Cfg3 L => B_slice.indicator (fun u₀ => h u₀ + ℓ * (h p.1.1 + h p.2)) p.1.2) =
        (Y0 ⁻¹' B_slice).indicator (fun p : Cfg3 L => h p.1.2 + ℓ * (h p.1.1 + h p.2)) := by
      funext p; by_cases hp : p.1.2 ∈ B_slice <;> simp [Y0, hp]
    rw [hrew]
    exact ((h.measurable'.comp m_0).add
      (measurable_const.mul ((h.measurable'.comp m_m).add (h.measurable'.comp m_p)))).indicator hB
  bounded' := by
    obtain ⟨Mh, hMh⟩ := h.bounded'
    refine ⟨Mh + |ℓ| * (Mh + Mh), fun p => ?_⟩
    by_cases hp : p.1.2 ∈ B_slice
    · simp only [Set.indicator_of_mem hp]
      calc |h p.1.2 + ℓ * (h p.1.1 + h p.2)|
          ≤ |h p.1.2| + |ℓ * (h p.1.1 + h p.2)| := abs_add_le _ _
        _ = |h p.1.2| + |ℓ| * |h p.1.1 + h p.2| := by rw [abs_mul]
        _ ≤ Mh + |ℓ| * (|h p.1.1| + |h p.2|) :=
            add_le_add (hMh _) (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _))
        _ ≤ Mh + |ℓ| * (Mh + Mh) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add (hMh _) (hMh _)) (abs_nonneg _))
    · simp only [Set.indicator_of_notMem hp, abs_zero]
      have hMh0 : 0 ≤ Mh := (abs_nonneg _).trans (hMh (fun _ => 1))
      positivity

lemma lyapunovLift3_supp (B_slice : Set (Cfg L)) (hBs : MeasurableSet B_slice)
    (h : BoundedMeasurableObs (Cfg L)) (ℓ : ℝ) {p : Cfg3 L} (hp : p ∉ Y0 ⁻¹' B_slice) :
    lyapunovLift3 B_slice hBs h ℓ p = 0 := by
  change B_slice.indicator (fun u₀ => h u₀ + ℓ * (h p.1.1 + h p.2)) p.1.2 = 0
  have hp' : p.1.2 ∉ B_slice := hp
  simp [hp']

lemma one_le_lyapunovLift3 (B_slice : Set (Cfg L)) (hBs : MeasurableSet B_slice)
    {h : BoundedMeasurableObs (Cfg L)} (hnn : ∀ U, 0 ≤ h U) (h1 : ∀ U ∈ B_slice, 1 ≤ h U)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {p : Cfg3 L} (hp : p ∈ Y0 ⁻¹' B_slice) :
    1 ≤ lyapunovLift3 B_slice hBs h ℓ p := by
  have hp' : p.1.2 ∈ B_slice := hp
  change 1 ≤ B_slice.indicator (fun u₀ => h u₀ + ℓ * (h p.1.1 + h p.2)) p.1.2
  rw [Set.indicator_of_mem hp']
  have hterm : 0 ≤ ℓ * (h p.1.1 + h p.2) := mul_nonneg hℓ (add_nonneg (hnn _) (hnn _))
  linarith [h1 p.1.2 hp']

/-- **KEY LYAPUNOV LIFT THEOREM (Absorbing `K = (S + S*)/2` Backtracking Identically):**
If `h` is supported on `B_slice`, `0 ≤ h`, and `∀ U, killedDoobP E B_slice hBs h U ≤ r * h U`
for `0 ≤ r ≤ 1`, then with `ℓ := liftedEigenval r = (r + √(r² + 8)) / 4`, the 3-slice lift
`F_B := lyapunovLift3 B_slice hBs h ℓ` satisfies pointwise EVERYWHERE:
  `killedOpK E (Y0 ⁻¹' B_slice) _ F_B p ≤ ℓ * F_B p`. -/
theorem killedOpK_lyapunovLift3_le (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B_slice : Set (Cfg L)) (hBs : MeasurableSet B_slice)
    {h : BoundedMeasurableObs (Cfg L)}
    (hsupp : ∀ U, U ∉ B_slice → h U = 0)
    (hnn : ∀ U, 0 ≤ h U)
    {r : ℝ} (_hr0 : 0 ≤ r) (_hr1 : r ≤ 1)
    (hPh : ∀ U, killedDoobP E B_slice hBs h U ≤ r * h U) (p : Cfg3 L) :
    let B : Set (Cfg3 L) := Y0 ⁻¹' B_slice
    let hB : MeasurableSet B := (measurable_snd.comp measurable_fst) hBs
    let ℓ : ℝ := liftedEigenval r
    killedOpK E B hB (lyapunovLift3 B_slice hBs h ℓ) p ≤
      ℓ * lyapunovLift3 B_slice hBs h ℓ p := by
  intro B hB ℓ
  have hℓ_pos : 0 < ℓ := by
    dsimp only [ℓ, liftedEigenval]
    have hsq : 0 < Real.sqrt (r ^ 2 + 8) := Real.sqrt_pos.mpr (by nlinarith)
    linarith
  have hquad : 2 * ℓ ^ 2 = 1 + ℓ * r := by
    have hq := liftedEigenval_quad r
    dsimp only [ℓ]; linarith
  have hres_F : restrictObs B hB (lyapunovLift3 B_slice hBs h ℓ) = lyapunovLift3 B_slice hBs h ℓ :=
    restrictObs_eq_self_of_supp B hB (fun q hq => lyapunovLift3_supp B_slice hBs h ℓ hq)
  by_cases hp : p ∈ B
  · have hp' : p.1.2 ∈ B_slice := hp
    have hKeq : killedOpK E B hB (lyapunovLift3 B_slice hBs h ℓ) p =
        (1 / 2 : ℝ) * (pathShiftFwd E (lyapunovLift3 B_slice hBs h ℓ) p +
          pathShiftBwd E (lyapunovLift3 B_slice hBs h ℓ) p) := by
      unfold killedOpK
      rw [hres_F, restrictObs_apply, Set.indicator_of_mem hp, pathShiftSym_apply]
    rw [hKeq]
    -- Bound forward shift `S(F_B)(p) ≤ (1 + ℓ * r) * h p.2 + ℓ * h p.1.2`
    have hfwd : pathShiftFwd E (lyapunovLift3 B_slice hBs h ℓ) p ≤
        (1 + ℓ * r) * h p.2 + ℓ * h p.1.2 := by
      rw [pathShiftFwd_eq_integral_doobKernelK]
      by_cases hup : p.2 ∈ B_slice
      · have hpt : ∀ V, lyapunovLift3 B_slice hBs h ℓ ((p.1.2, p.2), V) =
            (h p.2 + ℓ * h p.1.2) + ℓ * h V := fun V => by
          change B_slice.indicator (fun u₀ => h u₀ + ℓ * (h p.1.2 + h V)) p.2 = _
          rw [Set.indicator_of_mem hup]; ring
        simp_rw [hpt]
        rw [integral_add (integrable_const _) ((h.integrable _).const_mul ℓ),
          integral_const, probReal_univ, one_smul, integral_const_mul,
          integral_doobKernelK E h p.2]
        have hPh_up : doobMarkovOp E h p.2 ≤ r * h p.2 := by
          have h1 := hPh p.2
          have hmul : indObs B_slice hBs * h = h := by
            ext V; by_cases hV : V ∈ B_slice <;> simp [indObs_apply, hV, hsupp]
          change indObs B_slice hBs p.2 * doobMarkovOp E (indObs B_slice hBs * h) p.2 ≤ r * h p.2 at h1
          rw [hmul] at h1
          simpa [indObs_apply, hup] using h1
        nlinarith
      · have hpt0 : ∀ V, lyapunovLift3 B_slice hBs h ℓ ((p.1.2, p.2), V) = 0 := fun V => by
          change B_slice.indicator (fun u₀ => h u₀ + ℓ * (h p.1.2 + h V)) p.2 = 0
          rw [Set.indicator_of_notMem hup]
        simp_rw [hpt0, integral_zero]
        rw [hsupp p.2 hup, mul_zero, zero_add]
        exact mul_nonneg hℓ_pos.le (hnn p.1.2)
    -- Bound backward shift `S*(F_B)(p) ≤ (1 + ℓ * r) * h p.1.1 + ℓ * h p.1.2`
    have hbwd : pathShiftBwd E (lyapunovLift3 B_slice hBs h ℓ) p ≤
        (1 + ℓ * r) * h p.1.1 + ℓ * h p.1.2 := by
      rw [pathShiftBwd_eq_integral_doobKernelK]
      by_cases hum : p.1.1 ∈ B_slice
      · have hpt : ∀ W, lyapunovLift3 B_slice hBs h ℓ ((W, p.1.1), p.1.2) =
            (h p.1.1 + ℓ * h p.1.2) + ℓ * h W := fun W => by
          change B_slice.indicator (fun u₀ => h u₀ + ℓ * (h W + h p.1.2)) p.1.1 = _
          rw [Set.indicator_of_mem hum]; ring
        simp_rw [hpt]
        rw [integral_add (integrable_const _) ((h.integrable _).const_mul ℓ),
          integral_const, probReal_univ, one_smul, integral_const_mul,
          integral_doobKernelK E h p.1.1]
        have hPh_um : doobMarkovOp E h p.1.1 ≤ r * h p.1.1 := by
          have h1 := hPh p.1.1
          have hmul : indObs B_slice hBs * h = h := by
            ext V; by_cases hV : V ∈ B_slice <;> simp [indObs_apply, hV, hsupp]
          change indObs B_slice hBs p.1.1 * doobMarkovOp E (indObs B_slice hBs * h) p.1.1 ≤ r * h p.1.1 at h1
          rw [hmul] at h1
          simpa [indObs_apply, hum] using h1
        nlinarith
      · have hpt0 : ∀ W, lyapunovLift3 B_slice hBs h ℓ ((W, p.1.1), p.1.2) = 0 := fun W => by
          change B_slice.indicator (fun u₀ => h u₀ + ℓ * (h W + h p.1.2)) p.1.1 = 0
          rw [Set.indicator_of_notMem hum]
        simp_rw [hpt0, integral_zero]
        rw [hsupp p.1.1 hum, mul_zero, zero_add]
        exact mul_nonneg hℓ_pos.le (hnn p.1.2)
    have hF_eq : lyapunovLift3 B_slice hBs h ℓ p = h p.1.2 + ℓ * (h p.1.1 + h p.2) := by
      change B_slice.indicator (fun u₀ => h u₀ + ℓ * (h p.1.1 + h p.2)) p.1.2 = _
      rw [Set.indicator_of_mem hp']
    rw [hF_eq]
    have hcombine : (1 / 2 : ℝ) * (((1 + ℓ * r) * h p.2 + ℓ * h p.1.2) +
          ((1 + ℓ * r) * h p.1.1 + ℓ * h p.1.2)) =
        ℓ * (h p.1.2 + ℓ * (h p.1.1 + h p.2)) := by
      linear_combination (h p.1.1 + h p.2) * (1 / 2 : ℝ) * hquad.symm
    linarith
  · rw [lyapunovLift3_supp B_slice hBs h ℓ hp, mul_zero]
    unfold killedOpK
    simp [restrictObs_apply, hp]

end ThreeSliceLyapunovLift

-- ============================================================================
-- Section 3: Positive-Test-Function Schur Variational Bound & Order-`a` Corollary
-- ============================================================================

section SchurVariationalBound

/-- **Positive-Test-Function Schur Variational Lower Bound:**
For ANY measurable `B` with `0 < (threeSliceLaw E).real B`, ANY `F_B` supported on `B` with
`∀ p ∈ B, 1 ≤ F_B p`, and ANY `ℓ : ℝ` with `∀ p, killedOpK E B hB F_B p ≤ ℓ * F_B p`:
  `1 - ℓ ≤ killedLambdaK E B`. -/
theorem killedLambdaK_ge_one_sub_of_superharmonic
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B : Set (Cfg3 L)) (hB : MeasurableSet B) (hB_pos : 0 < (threeSliceLaw E).real B)
    (F_B : BoundedMeasurableObs (Cfg3 L))
    (hF_supp : ∀ p, p ∉ B → F_B p = 0)
    (hF_ge1 : ∀ p ∈ B, 1 ≤ F_B p)
    {ℓ : ℝ} (hsuper : ∀ p, killedOpK E B hB F_B p ≤ ℓ * F_B p) :
    1 - ℓ ≤ killedLambdaK E B := by
  have hF_nn : ∀ p, 0 ≤ F_B p := fun p => by
    by_cases hp : p ∈ B
    · linarith [hF_ge1 p hp]
    · rw [hF_supp p hp]
  have hne : ({q : ℝ | ∃ G : BoundedMeasurableObs (Cfg3 L),
      (∀ p, p ∉ B → G p = 0) ∧
      0 < ∫ p, (G p) ^ 2 ∂(threeSliceLaw E) ∧
      q = dirichletK E G / ∫ p, (G p) ^ 2 ∂(threeSliceLaw E)}).Nonempty := by
    have hsq : ∫ p, (indThreeSliceObs B hB p) ^ 2 ∂(threeSliceLaw E) = (threeSliceLaw E).real B := by
      have hrew : (fun p : Cfg3 L => (indThreeSliceObs B hB p) ^ 2) =
          B.indicator (fun _ => (1 : ℝ)) := by
        funext p; by_cases hp : p ∈ B <;> simp [indThreeSliceObs_apply, hp]
      rw [hrew, integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]
    exact ⟨_, indThreeSliceObs B hB, fun p hp => by simp [indThreeSliceObs_apply, hp],
      by rw [hsq]; exact hB_pos, rfl⟩
  unfold killedLambdaK
  refine le_csInf hne ?_
  rintro q ⟨G, hsupp, hGpos, rfl⟩
  -- Define `H := 1_B · (G / F_B)`, bounded by `M_G` because `1 ≤ F_B` on `B`!
  obtain ⟨MG, hMG⟩ := G.bounded'
  let H : BoundedMeasurableObs (Cfg3 L) :=
    ⟨B.indicator (fun p => G p / F_B p),
      (G.measurable'.div F_B.measurable').indicator hB,
      ⟨MG, fun p => by
        by_cases hp : p ∈ B
        · rw [Set.indicator_of_mem hp, abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one (hF_ge1 p hp))]
          calc |G p| / F_B p ≤ |G p| / 1 :=
                div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one (hF_ge1 p hp)
            _ = |G p| := div_one _
            _ ≤ MG := hMG p
        · rw [Set.indicator_of_notMem hp, abs_zero]
          exact (abs_nonneg _).trans (hMG ((fun _ => 1, fun _ => 1), fun _ => 1))⟩⟩
  have hG_eq : G = H * F_B := by
    ext p
    by_cases hp : p ∈ B
    · change G p = B.indicator (fun q => G q / F_B q) p * F_B p
      rw [Set.indicator_of_mem hp, div_mul_cancel₀ _ (lt_of_lt_of_le zero_lt_one (hF_ge1 p hp)).ne']
    · change G p = B.indicator (fun q => G q / F_B q) p * F_B p
      rw [Set.indicator_of_notMem hp, zero_mul, hsupp p hp]
  -- Pointwise for every `p`: `2 * G p * K_B G p ≤ F_B p * K_B (H² F_B) p + (H² F_B) p * K_B F_B p`
  have hpt : ∀ p : Cfg3 L,
      2 * (G p * killedOpK E B hB G p) ≤
        F_B p * killedOpK E B hB (H * H * F_B) p +
          (H * H * F_B) p * killedOpK E B hB F_B p := by
    intro p
    set lam := H p
    have hsq_obs : (H - lam • (1 : BoundedMeasurableObs (Cfg3 L))) *
        (H - lam • (1 : BoundedMeasurableObs (Cfg3 L))) * F_B =
        (H * H * F_B) - (2 * lam) • G + (lam ^ 2) • F_B := by
      ext x
      rw [hG_eq]
      change (H x - lam * 1) * (H x - lam * 1) * F_B x =
        H x * H x * F_B x - (2 * lam) * (H x * F_B x) + lam ^ 2 * F_B x
      ring
    have hnn_quad : 0 ≤ killedOpK E B hB
        ((H - lam • (1 : BoundedMeasurableObs (Cfg3 L))) *
          (H - lam • (1 : BoundedMeasurableObs (Cfg3 L))) * F_B) p :=
      killedOpK_nonneg E B hB (fun x => mul_nonneg (mul_self_nonneg _) (hF_nn x)) p
    rw [hsq_obs] at hnn_quad
    have hlin : killedOpK E B hB ((H * H * F_B) - (2 * lam) • G + (lam ^ 2) • F_B) p =
        killedOpK E B hB (H * H * F_B) p - (2 * lam) * killedOpK E B hB G p +
          lam ^ 2 * killedOpK E B hB F_B p := by
      have hsub : (H * H * F_B) - (2 * lam) • G = (H * H * F_B) + (-(2 * lam)) • G := by
        ext x; change (H * H * F_B) x - (2 * lam) * G x = (H * H * F_B) x + (-(2 * lam)) * G x; ring
      rw [hsub, killedOpK_add, killedOpK_add, killedOpK_smul, killedOpK_smul]
      change killedOpK E B hB (H * H * F_B) p + (-(2 * lam)) * killedOpK E B hB G p +
        lam ^ 2 * killedOpK E B hB F_B p = _
      ring
    rw [hlin] at hnn_quad
    have hmul := mul_nonneg (hF_nn p) hnn_quad
    have hGp : G p = lam * F_B p := by
      rw [hG_eq]; rfl
    have hH2F : (H * H * F_B) p = lam ^ 2 * F_B p := by
      change lam * lam * F_B p = lam ^ 2 * F_B p; ring
    rw [hH2F, hGp]
    linarith
  -- Integrate and apply `killedOpK_selfAdjoint`
  have hinner_le : l2Inner (threeSliceLaw E) G (killedOpK E B hB G) ≤
      ℓ * l2NormSq (threeSliceLaw E) G := by
    have hint : 2 * l2Inner (threeSliceLaw E) G (killedOpK E B hB G) ≤
        l2Inner (threeSliceLaw E) F_B (killedOpK E B hB (H * H * F_B)) +
          l2Inner (threeSliceLaw E) (H * H * F_B) (killedOpK E B hB F_B) := by
      unfold l2Inner
      have hiL : Integrable (fun p : Cfg3 L => 2 * (G p * killedOpK E B hB G p)) (threeSliceLaw E) :=
        ((G * killedOpK E B hB G).integrable _).const_mul 2
      have hiR1 : Integrable (fun p : Cfg3 L => F_B p * killedOpK E B hB (H * H * F_B) p) (threeSliceLaw E) :=
        (F_B * killedOpK E B hB (H * H * F_B)).integrable _
      have hiR2 : Integrable (fun p : Cfg3 L => (H * H * F_B) p * killedOpK E B hB F_B p) (threeSliceLaw E) :=
        ((H * H * F_B) * killedOpK E B hB F_B).integrable _
      rw [← integral_const_mul, ← integral_add hiR1 hiR2]
      exact integral_mono hiL (hiR1.add hiR2) hpt
    rw [killedOpK_selfAdjoint E B hB F_B (H * H * F_B)] at hint
    have hsym : l2Inner (threeSliceLaw E) (killedOpK E B hB F_B) (H * H * F_B) =
        l2Inner (threeSliceLaw E) (H * H * F_B) (killedOpK E B hB F_B) := by
      unfold l2Inner; refine integral_congr_ae (Eventually.of_forall fun p => by dsimp only; exact mul_comm _ _)
    rw [hsym] at hint
    have hbound : l2Inner (threeSliceLaw E) (H * H * F_B) (killedOpK E B hB F_B) ≤
        ℓ * l2NormSq (threeSliceLaw E) G := by
      unfold l2Inner l2NormSq
      rw [← integral_const_mul]
      simp_rw [sq]
      refine integral_mono (((H * H * F_B) * killedOpK E B hB F_B).integrable _)
        (((G * G).integrable _).const_mul ℓ) fun p => ?_
      change (H p * H p * F_B p) * killedOpK E B hB F_B p ≤ ℓ * (G p * G p)
      have hH2F_nn : 0 ≤ H p * H p * F_B p := mul_nonneg (mul_self_nonneg _) (hF_nn p)
      calc (H p * H p * F_B p) * killedOpK E B hB F_B p
          ≤ (H p * H p * F_B p) * (ℓ * F_B p) := mul_le_mul_of_nonneg_left (hsuper p) hH2F_nn
        _ = ℓ * ((H p * F_B p) * (H p * F_B p)) := by ring
        _ = ℓ * (G p * G p) := by rw [hG_eq]; rfl
    linarith
  -- Convert `⟨G, K_B G⟩ = ⟨G, K G⟩` (since `G` is supported on `B`) and conclude
  have hKeq : l2Inner (threeSliceLaw E) G (pathShiftSym E G) =
      l2Inner (threeSliceLaw E) G (killedOpK E B hB G) := by
    unfold l2Inner killedOpK
    rw [restrictObs_eq_self_of_supp B hB hsupp]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change G p * pathShiftSym E G p = G p * restrictObs B hB (pathShiftSym E G) p
    by_cases hp : p ∈ B
    · simp [restrictObs_apply, hp]
    · simp [restrictObs_apply, hp, hsupp p hp]
  have hdir_eq : dirichletK E G =
      l2NormSq (threeSliceLaw E) G - l2Inner (threeSliceLaw E) G (pathShiftSym E G) := by
    unfold dirichletK l2NormSq l2Inner
    have hpt2 : (fun p : Cfg3 L => G p * (G p - pathShiftSym E G p)) =
        fun p => (G * G) p - (G * pathShiftSym E G) p := by
      funext p; change G p * (G p - pathShiftSym E G p) = G p * G p - G p * pathShiftSym E G p; ring
    rw [hpt2, integral_sub ((G * G).integrable _) ((G * pathShiftSym E G).integrable _)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change G p * G p = G p ^ 2; rw [sq]
  have hnorm_eq : l2NormSq (threeSliceLaw E) G = ∫ p, (G p) ^ 2 ∂(threeSliceLaw E) := rfl
  rw [hdir_eq, hKeq, ← hnorm_eq, le_div_iff₀ (by rwa [hnorm_eq])]
  linarith

/-- Universal constant comparison `1 - liftedEigenval r ≥ (1 - r) / 4` for all `0 ≤ r ≤ 1`. -/
lemma one_sub_liftedEigenval_ge_quarter {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 - r) / 4 ≤ 1 - liftedEigenval r := by
  have hℓ_ge : (1 / 2 : ℝ) ≤ liftedEigenval r := by
    unfold liftedEigenval
    have hsq : (2 : ℝ) ≤ Real.sqrt (r ^ 2 + 8) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have hℓ_pos : 0 < liftedEigenval r := by linarith
  have hden_le : 2 + (liftedEigenval r)⁻¹ ≤ 4 := by
    have hinv : (liftedEigenval r)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hℓ_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    linarith
  rw [one_sub_liftedEigenval_eq r, one_div]
  exact div_le_div_of_nonneg_left (by linarith) (by positivity) hden_le

/-- **MAIN THEOREM 1 (Multi-Step 1-Slice Doob Survival ⇒ 3-Slice `killedLambdaK` Lower Bound):**
For ANY measurable `B_slice` with `0 < (threeSliceLaw E).real (Y0 ⁻¹' B_slice)`, ANY `t ≥ 1`,
and ANY `0 < q < 1`, if the 1-slice killed Doob operator satisfies
`∀ U, killedDoobPPow E B_slice hBs t (indObs B_slice hBs) U ≤ 1 - q`, then:
  `q / (4 * t) ≤ (1 - (1 - q) ^ (1 / t)) / 4 ≤ 1 - liftedEigenval ((1 - q) ^ (1 / t)) ≤ killedLambdaK E (Y0 ⁻¹' B_slice)`. -/
theorem killedLambdaK_ge_of_doob_multiStep_survival
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B_slice : Set (Cfg L)) (hBs : MeasurableSet B_slice)
    (hB_pos : 0 < (threeSliceLaw E).real (Y0 ⁻¹' B_slice))
    {t : ℕ} (ht : 1 ≤ t) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hsurv : ∀ U, killedDoobPPow E B_slice hBs t (indObs B_slice hBs) U ≤ 1 - q) :
    q / (4 * (t : ℝ)) ≤ (1 - (1 - q) ^ ((1 : ℝ) / (t : ℝ))) / 4 ∧
    (1 - (1 - q) ^ ((1 : ℝ) / (t : ℝ))) / 4 ≤
      1 - liftedEigenval ((1 - q) ^ ((1 : ℝ) / (t : ℝ))) ∧
    1 - liftedEigenval ((1 - q) ^ ((1 : ℝ) / (t : ℝ))) ≤
      killedLambdaK E (Y0 ⁻¹' B_slice) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  set r := (1 - q) ^ ((1 : ℝ) / (t : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by linarith) _
  have hr_le1 : r ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) (by positivity)
  have hrt : r ^ t = 1 - q := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), one_div_mul_cancel ht_pos.ne',
      Real.rpow_one]
  set h := doobResolventH E B_slice hBs r t
  set ℓ := liftedEigenval r
  have hℓ_nn : 0 ≤ ℓ := by
    dsimp only [ℓ, liftedEigenval]
    have hsq : 0 ≤ Real.sqrt (r ^ 2 + 8) := Real.sqrt_nonneg _
    linarith
  have hPh : ∀ U, killedDoobP E B_slice hBs h U ≤ r * h U :=
    killedDoobP_doobResolventH_le E B_slice hBs ht hr_pos (fun U => by rw [hrt]; exact hsurv U)
  let B : Set (Cfg3 L) := Y0 ⁻¹' B_slice
  let hB : MeasurableSet B := (measurable_snd.comp measurable_fst) hBs
  have hsuper : ∀ p, killedOpK E B hB (lyapunovLift3 B_slice hBs h ℓ) p ≤
      ℓ * lyapunovLift3 B_slice hBs h ℓ p :=
    killedOpK_lyapunovLift3_le E B_slice hBs
      (fun U hU => doobResolventH_supp E B_slice hBs r t hU)
      (doobResolventH_nonneg E B_slice hBs hr_pos t)
      hr_pos.le hr_le1 hPh
  have hvar : 1 - ℓ ≤ killedLambdaK E B :=
    killedLambdaK_ge_one_sub_of_superharmonic E B hB hB_pos
      (lyapunovLift3 B_slice hBs h ℓ)
      (fun p hp => lyapunovLift3_supp B_slice hBs h ℓ hp)
      (fun p hp => one_le_lyapunovLift3 B_slice hBs
        (doobResolventH_nonneg E B_slice hBs hr_pos t)
        (fun U hU => one_le_doobResolventH E B_slice hBs hr_pos ht hU) hℓ_nn hp)
      hsuper
  have hqtr : (1 - r) / 4 ≤ 1 - ℓ := one_sub_liftedEigenval_ge_quarter hr_pos.le hr_le1
  have hel : q / (4 * (t : ℝ)) ≤ (1 - r) / 4 := by
    have hd := div_le_one_sub_rpow hq0.le hq1.le ht
    have hrew : q / (4 * (t : ℝ)) = (q / (t : ℝ)) / 4 := by ring
    rw [hrew]
    exact div_le_div_of_nonneg_right hd (by norm_num)
  exact ⟨hel, hqtr, hvar⟩

/-- **MAIN COROLLARY (Order-`a` `killedLambdaK` from `O(1/a)`-Step 1-Slice Doob Survival):**
If `t ≥ 1`, `(t : ℝ) ≤ C_t / a`, `0 < q₀ ≤ q < 1`, `0 < a`, `0 < C_t`,
`0 < (threeSliceLaw E).real (Y0 ⁻¹' B_slice)`, and
`∀ U, killedDoobPPow E B_slice hBs t (indObs B_slice hBs) U ≤ 1 - q`, then:
  `(q₀ / (4 * C_t)) * a ≤ killedLambdaK E (Y0 ⁻¹' B_slice)`. -/
theorem killedLambdaK_ge_order_a_of_doob_multiStep_survival
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B_slice : Set (Cfg L)) (hBs : MeasurableSet B_slice)
    (hB_pos : 0 < (threeSliceLaw E).real (Y0 ⁻¹' B_slice))
    {t : ℕ} (ht : 1 ≤ t) {a C_t q₀ q : ℝ}
    (ha : 0 < a) (hCt : 0 < C_t) (ht_ub : (t : ℝ) ≤ C_t / a)
    (hq₀ : 0 < q₀) (hq_ge : q₀ ≤ q) (hq1 : q < 1)
    (hsurv : ∀ U, killedDoobPPow E B_slice hBs t (indObs B_slice hBs) U ≤ 1 - q) :
    (q₀ / (4 * C_t)) * a ≤ killedLambdaK E (Y0 ⁻¹' B_slice) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmain := killedLambdaK_ge_of_doob_multiStep_survival E B_slice hBs hB_pos ht
    (lt_of_lt_of_le hq₀ hq_ge) hq1 hsurv
  have hord : (q₀ / (4 * C_t)) * a ≤ q / (4 * (t : ℝ)) := by
    have hta : (t : ℝ) * a ≤ C_t := (le_div_iff₀ ha).mp ht_ub
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc q₀ * a * (4 * (t : ℝ)) = 4 * q₀ * ((t : ℝ) * a) := by ring
      _ ≤ 4 * q₀ * C_t := mul_le_mul_of_nonneg_left hta (by positivity)
      _ ≤ 4 * q * C_t := mul_le_mul_of_nonneg_right (by linarith) hCt.le
      _ = q * (4 * C_t) := by ring
  exact hord.trans (hmain.1.trans (hmain.2.1.trans hmain.2.2))

/-- Unkilled `t`-step Doob Markov iterate `P^t f`. -/
def doobPow (E : PrincipalEigenpair (spatialTorus3D L) β) :
    ℕ → BoundedMeasurableObs (Cfg L) → BoundedMeasurableObs (Cfg L)
  | 0, f => f
  | k + 1, f => doobMarkovOp E (doobPow E k f)

lemma doobPow_one (E : PrincipalEigenpair (spatialTorus3D L) β) :
    ∀ t, doobPow E t 1 = 1
  | 0 => rfl
  | k + 1 => by simp only [doobPow, doobPow_one E k, doobMarkovOp_one]

lemma doobPow_add (E : PrincipalEigenpair (spatialTorus3D L) β) :
    ∀ t (f g : BoundedMeasurableObs (Cfg L)),
      doobPow E t (f + g) = doobPow E t f + doobPow E t g
  | 0, _, _ => rfl
  | k + 1, f, g => by simp only [doobPow, doobPow_add E k f g, map_add]

lemma doobPow_mono (E : PrincipalEigenpair (spatialTorus3D L) β) :
    ∀ t {f g : BoundedMeasurableObs (Cfg L)}, (∀ U, f U ≤ g U) →
      ∀ U, doobPow E t f U ≤ doobPow E t g U
  | 0, _, _, hfg, U => hfg U
  | k + 1, f, g, hfg, U => by
      simp only [doobPow]
      have hnn := doobMarkovOp_nonneg E (f := doobPow E k g - doobPow E k f)
        (fun V => sub_nonneg.mpr (doobPow_mono E k hfg V)) U
      rw [map_sub] at hnn
      change 0 ≤ doobMarkovOp E (doobPow E k g) U - doobMarkovOp E (doobPow E k f) U at hnn
      linarith

/-- **Unkilled-to-Killed Connector (`seq 3881`):**
Pointwise `P_B^t(1_{B_slice}) ≤ P^t(1_{B_slice}) = 1 - P^t(1_{B_sliceᶜ})` for every `t : ℕ`. -/
theorem killedDoobPPow_le_one_sub_doobPow_compl
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B_slice : Set (Cfg L)) (hBs : MeasurableSet B_slice) (t : ℕ) (U : Cfg L) :
    killedDoobPPow E B_slice hBs t (indObs B_slice hBs) U ≤
      1 - doobPow E t (indObs B_sliceᶜ hBs.compl) U := by
  have hle : ∀ n V, killedDoobPPow E B_slice hBs n (indObs B_slice hBs) V ≤
      doobPow E n (indObs B_slice hBs) V := by
    intro n
    induction n with
    | zero =>
        intro V; change indObs B_slice hBs V * indObs B_slice hBs V ≤ indObs B_slice hBs V
        by_cases hV : V ∈ B_slice <;> simp [indObs_apply, hV]
    | succ k ih =>
        intro V
        simp only [killedDoobPPow, killedDoobP, doobPow]
        have hstep1 : indObs B_slice hBs V *
            doobMarkovOp E (indObs B_slice hBs * killedDoobPPow E B_slice hBs k (indObs B_slice hBs)) V ≤
            doobMarkovOp E (indObs B_slice hBs * killedDoobPPow E B_slice hBs k (indObs B_slice hBs)) V := by
          have hnn : 0 ≤ doobMarkovOp E
              (indObs B_slice hBs * killedDoobPPow E B_slice hBs k (indObs B_slice hBs)) V :=
            doobMarkovOp_nonneg E (fun W => mul_nonneg (indObs_nonneg _ _ W)
              (killedDoobPPow_nonneg E B_slice hBs k (indObs_nonneg _ _) W)) V
          by_cases hV : V ∈ B_slice
          · simp [indObs_apply, hV]
          · simp only [indObs_apply, Set.indicator_of_notMem hV, zero_mul]; exact hnn
        have hstep2 : doobMarkovOp E (indObs B_slice hBs * killedDoobPPow E B_slice hBs k (indObs B_slice hBs)) V ≤
            doobMarkovOp E (doobPow E k (indObs B_slice hBs)) V := by
          have hsub : ∀ W, (indObs B_slice hBs * killedDoobPPow E B_slice hBs k (indObs B_slice hBs)) W ≤
              doobPow E k (indObs B_slice hBs) W := fun W => by
            have h1 : (indObs B_slice hBs * killedDoobPPow E B_slice hBs k (indObs B_slice hBs)) W ≤
                killedDoobPPow E B_slice hBs k (indObs B_slice hBs) W := by
              have hnn := killedDoobPPow_nonneg E B_slice hBs k (indObs_nonneg B_slice hBs) W
              change indObs B_slice hBs W * _ ≤ _
              by_cases hW : W ∈ B_slice
              · simp [indObs_apply, hW]
              · simp only [indObs_apply, Set.indicator_of_notMem hW, zero_mul]; exact hnn
            exact h1.trans (ih W)
          have hnn := doobMarkovOp_nonneg E
            (f := doobPow E k (indObs B_slice hBs) -
              indObs B_slice hBs * killedDoobPPow E B_slice hBs k (indObs B_slice hBs))
            (fun W => sub_nonneg.mpr (hsub W)) V
          rw [map_sub] at hnn
          change 0 ≤ doobMarkovOp E _ V - doobMarkovOp E _ V at hnn
          linarith
        exact hstep1.trans hstep2
  have hsum : doobPow E t (indObs B_slice hBs) U + doobPow E t (indObs B_sliceᶜ hBs.compl) U = 1 := by
    have h1 : indObs B_slice hBs + indObs B_sliceᶜ hBs.compl = 1 := by
      ext V; by_cases hV : V ∈ B_slice <;> simp [indObs_apply, hV]
    have h2 : doobPow E t (indObs B_slice hBs) + doobPow E t (indObs B_sliceᶜ hBs.compl) = 1 := by
      rw [← doobPow_add, h1, doobPow_one]
    exact congrFun (congrArg BoundedMeasurableObs.toFun h2) U
  linarith [hle t U]

/-- **Connector Corollary (`seq 3881`):**
A `t`-step unkilled Doob occupancy lower bound `∀ U, q ≤ P^t(1_{B_sliceᶜ})(U)` (`t ≥ 1`, `0 < q < 1`)
on a middle-slice pullback `B = Y0 ⁻¹' B_slice` (e.g., the larger event containing an IMS cutoff
support) immediately implies:
  `q / (4 * t) ≤ (1 - (1 - q) ^ (1 / t)) / 4 ≤ 1 - liftedEigenval ((1 - q) ^ (1 / t)) ≤ killedLambdaK E (Y0 ⁻¹' B_slice)`. -/
theorem killedLambdaK_ge_of_doob_multiStep_occupancy
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B_slice : Set (Cfg L)) (hBs : MeasurableSet B_slice)
    (hB_pos : 0 < (threeSliceLaw E).real (Y0 ⁻¹' B_slice))
    {t : ℕ} (ht : 1 ≤ t) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hocc : ∀ U, q ≤ doobPow E t (indObs B_sliceᶜ hBs.compl) U) :
    q / (4 * (t : ℝ)) ≤ (1 - (1 - q) ^ ((1 : ℝ) / (t : ℝ))) / 4 ∧
    (1 - (1 - q) ^ ((1 : ℝ) / (t : ℝ))) / 4 ≤
      1 - liftedEigenval ((1 - q) ^ ((1 : ℝ) / (t : ℝ))) ∧
    1 - liftedEigenval ((1 - q) ^ ((1 : ℝ) / (t : ℝ))) ≤
      killedLambdaK E (Y0 ⁻¹' B_slice) :=
  killedLambdaK_ge_of_doob_multiStep_survival E B_slice hBs hB_pos ht hq0 hq1 fun U => by
    have h1 := killedDoobPPow_le_one_sub_doobPow_compl E B_slice hBs t U
    linarith [hocc U]

end SchurVariationalBound

end

end MathIR.YM.SU2DoobMultiStepLyapunovKilled

#print axioms MathIR.YM.SU2DoobMultiStepLyapunovKilled.killedDoobP_doobResolventH_le
#print axioms MathIR.YM.SU2DoobMultiStepLyapunovKilled.killedOpK_lyapunovLift3_le
#print axioms MathIR.YM.SU2DoobMultiStepLyapunovKilled.killedLambdaK_ge_one_sub_of_superharmonic
#print axioms MathIR.YM.SU2DoobMultiStepLyapunovKilled.one_sub_liftedEigenval_ge_quarter
#print axioms MathIR.YM.SU2DoobMultiStepLyapunovKilled.killedLambdaK_ge_of_doob_multiStep_survival
#print axioms MathIR.YM.SU2DoobMultiStepLyapunovKilled.killedLambdaK_ge_order_a_of_doob_multiStep_survival
#print axioms MathIR.YM.SU2DoobMultiStepLyapunovKilled.killedDoobPPow_le_one_sub_doobPow_compl
#print axioms MathIR.YM.SU2DoobMultiStepLyapunovKilled.killedLambdaK_ge_of_doob_multiStep_occupancy
