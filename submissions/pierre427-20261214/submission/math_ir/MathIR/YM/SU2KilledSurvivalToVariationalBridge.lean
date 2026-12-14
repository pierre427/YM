/-
  MathIR/YM/SU2KilledSurvivalToVariationalBridge.lean

  Killed Survival-to-Variational Lower Bound (`K_B^t 1 ≤ 1 - q ⇒ λ_B ≥ 1 - (1 - q)^(1/t) ≥ q / t`),
  Order-`a` Scaling Corollary, Exact 2-Step Doob Escape Bound, and Finite-Scale Centered-Collar
  Instance on the Actual Symmetrized Wilson Triple Shift Operator `K`

  Status: kernel-checked exploratory_research module
  (`2026-12-02`; `leanprover/lean4:v4.32.0`, targeted Mathlib imports only, zero `sorry`, zero
  `admit`, zero `axiom`, zero `native_decide`, zero warnings, standard axioms
  `[propext, Classical.choice, Quot.sound]`).

  Mathematical content (dispatch item `seq 3864`, separate from `agy-ym-canonical-chain`'s
  two-shift variance and signed boundary modules):
  1. **Substochastic killed operator `killedOpK E B hB` & iterates `killedOpKPow E B hB t`:**
     Defined directly on `BoundedMeasurableObs (ThreeSliceConfig (spatialTorus3D L))` as
     `K_B G := restrictObs B hB (pathShiftSym E (restrictObs B hB G))`.
     Proved: linearity, positivity, monotonicity, self-adjointness on `L²(threeSliceLaw E)`,
     pointwise positive-operator Cauchy–Schwarz `(K_B^t G)² ≤ (K_B^t 1) · K_B^t(G²)`,
     and the Schur `L²` contraction `K_B^t 1 ≤ c ⇒ ‖K_B^t G‖₂² ≤ c² ‖G‖₂²`.
  2. **Sharp survival-to-variational lower bound (all `t ≥ 1`, zero spectral theorem):**
     Via self-adjoint log-convexity `‖K_B^{n+1} G‖₂⁴ ≤ ‖K_B^n G‖₂² · ‖K_B^{n+2} G‖₂²`,
     we prove for every `t ≥ 1`, `0 ≤ q ≤ 1`, and measurable `B` with `0 < (threeSliceLaw E).real B`:
       `(∀ p, killedOpKPow E B hB t 1 p ≤ 1 - q) → 1 - (1 - q) ^ (1 / t) ≤ killedLambdaK E B`,
     together with the sharp elementary lower bound `q / t ≤ 1 - (1 - q) ^ (1 / t)` and the
     order-`a` corollary (`t ≤ C_t / a`, `q ≥ q₀ > 0 ⇒ (q₀ / C_t) · a ≤ killedLambdaK E B`).
  3. **Exact 2-step middle-slice escape bound & finite-scale actual centered-collar instance:**
     For any middle-slice pullback `B = Y0 ⁻¹' B_slice` (`G_slice = B_sliceᶜ`), we prove:
       `killedOpKPow E B hB 2 1 p ≤ 1 - (1 / 4) * (P(1_{G_slice})(p.1.1) + P(1_{G_slice})(p.2))`,
     so `∀ U, q_esc ≤ P(1_{G_slice})(U)` implies
       `q_esc / 4 ≤ 1 - (1 - q_esc / 2) ^ (1 / 2) ≤ killedLambdaK E B`.
     At finite scale on the actual centered collar `centeredCollarExteriorPlaqs L B m s j r`,
     a 1-step Doob minorization gives an explicit strictly positive baseline `0 < q_base / 4 ≤ killedLambdaK`,
     with the global density ratio `kernelCMin / kernelCMax` kept explicit.
     An order-`a` lower bound follows from a uniform one-step Doob escape of size `c * a`
     via the two-step lemma, or from a direct constant escape probability in `O(1/a)`
     steps of the killed symmetric shift. For middle-slice pullbacks, the downstream
     `SU2DoobMultiStepLyapunovKilledBridge` converts multistep Doob occupancy directly
     into a variational bound.
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathIR.YM.SU2ActualKilledLambdaAndCenteredCollarBridge

open scoped BigOperators NNReal ENNReal
open MeasureTheory Filter Topology
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2VacuumOverlappingBlockComparison
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.SU2ThreeSliceBadExteriorVariance
open MathIR.YM.SU2WilsonBadExteriorEscape
open MathIR.YM.SU2FixedPhysicalBadBlockBudget
open MathIR.YM.SU2GlobalGoodSuperpolyKilledObstruction
open MathIR.YM.SU2ThreeSlicePathShiftKilledBridge
open MathIR.YM.SU2ActualKilledLambdaAndCenteredCollar

namespace MathIR.YM.SU2KilledSurvivalToVariational

noncomputable section

variable {L : ℕ} [NeZero L] {β : ℝ}

private abbrev Cfg (L : ℕ) [NeZero L] := SpatialConfig (spatialTorus3D L)
private abbrev Cfg3 (L : ℕ) [NeZero L] := ThreeSliceConfig (spatialTorus3D L)

-- ============================================================================
-- Section 1: Substochastic Killed Operator `K_B` & Iterates `K_B^t`
-- ============================================================================

section KilledOperator

/-- Substochastic killed operator `K_B G := 1_B · K(1_B · G)` on `ThreeSliceConfig (spatialTorus3D L)`. -/
def killedOpK (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B : Set (Cfg3 L)) (hB : MeasurableSet B)
    (G : BoundedMeasurableObs (Cfg3 L)) : BoundedMeasurableObs (Cfg3 L) :=
  restrictObs B hB (pathShiftSym E (restrictObs B hB G))

/-- Iterates `K_B^t` (`t = 0` is projection `1_B · G`; `t + 1` applies `K_B` to `K_B^t`). -/
def killedOpKPow (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B : Set (Cfg3 L)) (hB : MeasurableSet B) :
    ℕ → BoundedMeasurableObs (Cfg3 L) → BoundedMeasurableObs (Cfg3 L)
  | 0, G => restrictObs B hB G
  | t + 1, G => killedOpK E B hB (killedOpKPow E B hB t G)

lemma restrictObs_idem (B : Set (Cfg3 L)) (hB : MeasurableSet B)
    (G : BoundedMeasurableObs (Cfg3 L)) :
    restrictObs B hB (restrictObs B hB G) = restrictObs B hB G := by
  ext p
  by_cases hp : p ∈ B <;> simp [restrictObs_apply, hp]

lemma restrictObs_add (B : Set (Cfg3 L)) (hB : MeasurableSet B)
    (F G : BoundedMeasurableObs (Cfg3 L)) :
    restrictObs B hB (F + G) = restrictObs B hB F + restrictObs B hB G := by
  ext p
  by_cases hp : p ∈ B <;> simp [restrictObs_apply, hp]

lemma restrictObs_smul (B : Set (Cfg3 L)) (hB : MeasurableSet B)
    (c : ℝ) (G : BoundedMeasurableObs (Cfg3 L)) :
    restrictObs B hB (c • G) = c • restrictObs B hB G := by
  ext p
  by_cases hp : p ∈ B <;> simp [restrictObs_apply, hp]

lemma restrictObs_nonneg (B : Set (Cfg3 L)) (hB : MeasurableSet B)
    {G : BoundedMeasurableObs (Cfg3 L)} (hG : ∀ p, 0 ≤ G p) (p : Cfg3 L) :
    0 ≤ restrictObs B hB G p := by
  by_cases hp : p ∈ B <;> simp [restrictObs_apply, hp, hG p]

lemma restrictObs_eq_self_of_supp (B : Set (Cfg3 L)) (hB : MeasurableSet B)
    {G : BoundedMeasurableObs (Cfg3 L)} (hsupp : ∀ p, p ∉ B → G p = 0) :
    restrictObs B hB G = G := by
  ext p
  by_cases hp : p ∈ B
  · simp [restrictObs_apply, hp]
  · simp [restrictObs_apply, hp, hsupp p hp]

lemma killedOpK_add (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B : Set (Cfg3 L)) (hB : MeasurableSet B) (F G : BoundedMeasurableObs (Cfg3 L)) :
    killedOpK E B hB (F + G) = killedOpK E B hB F + killedOpK E B hB G := by
  unfold killedOpK
  rw [restrictObs_add, pathShiftSym_add, restrictObs_add]

lemma killedOpK_smul (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B : Set (Cfg3 L)) (hB : MeasurableSet B) (c : ℝ) (G : BoundedMeasurableObs (Cfg3 L)) :
    killedOpK E B hB (c • G) = c • killedOpK E B hB G := by
  unfold killedOpK
  rw [restrictObs_smul, pathShiftSym_smul, restrictObs_smul]

lemma killedOpK_nonneg (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B : Set (Cfg3 L)) (hB : MeasurableSet B) {G : BoundedMeasurableObs (Cfg3 L)}
    (hG : ∀ p, 0 ≤ G p) (p : Cfg3 L) :
    0 ≤ killedOpK E B hB G p :=
  restrictObs_nonneg B hB (pathShiftSym_nonneg E (restrictObs_nonneg B hB hG)) p

lemma killedOpK_selfAdjoint (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B : Set (Cfg3 L)) (hB : MeasurableSet B) (F G : BoundedMeasurableObs (Cfg3 L)) :
    l2Inner (threeSliceLaw E) F (killedOpK E B hB G) =
      l2Inner (threeSliceLaw E) (killedOpK E B hB F) G := by
  have h1 : l2Inner (threeSliceLaw E) F (killedOpK E B hB G) =
      l2Inner (threeSliceLaw E) (restrictObs B hB F) (pathShiftSym E (restrictObs B hB G)) := by
    unfold l2Inner killedOpK
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change F p * restrictObs B hB (pathShiftSym E (restrictObs B hB G)) p =
      restrictObs B hB F p * pathShiftSym E (restrictObs B hB G) p
    by_cases hp : p ∈ B <;> simp [restrictObs_apply, hp]
  have h2 : l2Inner (threeSliceLaw E) (killedOpK E B hB F) G =
      l2Inner (threeSliceLaw E) (pathShiftSym E (restrictObs B hB F)) (restrictObs B hB G) := by
    unfold l2Inner killedOpK
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change restrictObs B hB (pathShiftSym E (restrictObs B hB F)) p * G p =
      pathShiftSym E (restrictObs B hB F) p * restrictObs B hB G p
    by_cases hp : p ∈ B <;> simp [restrictObs_apply, hp]
  rw [h1, h2]
  exact pathShiftSym_selfAdjoint E (restrictObs B hB F) (restrictObs B hB G)

lemma killedOpKPow_add (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B : Set (Cfg3 L)) (hB : MeasurableSet B) :
    ∀ t (F G : BoundedMeasurableObs (Cfg3 L)),
      killedOpKPow E B hB t (F + G) = killedOpKPow E B hB t F + killedOpKPow E B hB t G
  | 0, F, G => restrictObs_add B hB F G
  | t + 1, F, G => by
      simp only [killedOpKPow]
      rw [killedOpKPow_add E B hB t F G, killedOpK_add]

lemma killedOpKPow_smul (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B : Set (Cfg3 L)) (hB : MeasurableSet B) :
    ∀ t (c : ℝ) (G : BoundedMeasurableObs (Cfg3 L)),
      killedOpKPow E B hB t (c • G) = c • killedOpKPow E B hB t G
  | 0, c, G => restrictObs_smul B hB c G
  | t + 1, c, G => by
      simp only [killedOpKPow]
      rw [killedOpKPow_smul E B hB t c G, killedOpK_smul]

lemma killedOpKPow_sub (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B : Set (Cfg3 L)) (hB : MeasurableSet B) (t : ℕ) (F G : BoundedMeasurableObs (Cfg3 L)) :
    killedOpKPow E B hB t (F - G) = killedOpKPow E B hB t F - killedOpKPow E B hB t G := by
  have hsub : F - G = F + (-1 : ℝ) • G := by
    ext p; change F p - G p = F p + (-1 : ℝ) * G p; ring
  rw [hsub, killedOpKPow_add, killedOpKPow_smul]
  ext p; change killedOpKPow E B hB t F p + (-1 : ℝ) * killedOpKPow E B hB t G p =
    killedOpKPow E B hB t F p - killedOpKPow E B hB t G p; ring

lemma killedOpKPow_nonneg (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B : Set (Cfg3 L)) (hB : MeasurableSet B) :
    ∀ t {G : BoundedMeasurableObs (Cfg3 L)}, (∀ p, 0 ≤ G p) → ∀ p, 0 ≤ killedOpKPow E B hB t G p
  | 0, _, hG, p => restrictObs_nonneg B hB hG p
  | t + 1, _, hG, p => killedOpK_nonneg E B hB (killedOpKPow_nonneg E B hB t hG) p

lemma killedOpKPow_mono (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B : Set (Cfg3 L)) (hB : MeasurableSet B) (t : ℕ)
    {F G : BoundedMeasurableObs (Cfg3 L)} (hFG : ∀ p, F p ≤ G p) (p : Cfg3 L) :
    killedOpKPow E B hB t F p ≤ killedOpKPow E B hB t G p := by
  have hnn : 0 ≤ killedOpKPow E B hB t (G - F) p :=
    killedOpKPow_nonneg E B hB t (fun q => sub_nonneg.mpr (hFG q)) p
  rw [killedOpKPow_sub] at hnn
  change 0 ≤ killedOpKPow E B hB t G p - killedOpKPow E B hB t F p at hnn
  linarith

lemma killedOpKPow_selfAdjoint (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B : Set (Cfg3 L)) (hB : MeasurableSet B) :
    ∀ t (F G : BoundedMeasurableObs (Cfg3 L)),
      l2Inner (threeSliceLaw E) F (killedOpKPow E B hB t G) =
        l2Inner (threeSliceLaw E) (killedOpKPow E B hB t F) G
  | 0, F, G => by
      unfold l2Inner killedOpKPow
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      change F p * restrictObs B hB G p = restrictObs B hB F p * G p
      by_cases hp : p ∈ B <;> simp [restrictObs_apply, hp]
  | t + 1, F, G => by
      simp only [killedOpKPow]
      rw [killedOpK_selfAdjoint, killedOpKPow_selfAdjoint E B hB t]
      -- Commute `killedOpK` past `killedOpKPow`: proved by the local induction `hcomm` below.
      have hcomm : ∀ n (H : BoundedMeasurableObs (Cfg3 L)),
          killedOpKPow E B hB n (killedOpK E B hB H) = killedOpK E B hB (killedOpKPow E B hB n H) := by
        intro n
        induction n with
        | zero =>
            intro H; simp only [killedOpKPow, killedOpK, restrictObs_idem]
        | succ k ih =>
            intro H; simp only [killedOpKPow]; rw [ih H]
      rw [hcomm t F]

end KilledOperator

-- ============================================================================
-- Section 2: Positive-Operator Cauchy–Schwarz & Schur `L²` Contraction
-- ============================================================================

section SchurContraction

/-- Pure quadratic discriminant helper: if `∀ λ : ℝ, 0 ≤ A - 2 * λ * B + λ ^ 2 * C` with `0 ≤ A`,
`0 ≤ C`, then `B ^ 2 ≤ A * C`. -/
private lemma sq_le_mul_of_quad_nonneg {A B C : ℝ} (hC : 0 ≤ C)
    (hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C) :
    B ^ 2 ≤ A * C := by
  by_cases hC0 : C = 0
  · subst hC0
    have hB0 : B = 0 := by
      by_contra hne
      have h1 := hquad ((A + 1) / (2 * B))
      have h2 : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by field_simp [hne]
      nlinarith
    subst hB0; simp
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    have h1 := hquad (B / C)
    have h2 : A - 2 * (B / C) * B + (B / C) ^ 2 * C = (A * C - B ^ 2) / C := by
      field_simp [hCpos.ne']; ring
    rw [h2] at h1
    have h3 : 0 ≤ A * C - B ^ 2 := by
      have := mul_nonneg h1 hCpos.le
      rwa [div_mul_cancel₀ _ hCpos.ne'] at this
    linarith

/-- **Pointwise Positive-Operator Cauchy–Schwarz for `K_B^t`:**
`(K_B^t G)(p)² ≤ (K_B^t 1)(p) * (K_B^t (G * G))(p)` for EVERY `t : ℕ`, `G`, and `p`. -/
theorem killedOpKPow_sq_le (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B : Set (Cfg3 L)) (hB : MeasurableSet B) (t : ℕ)
    (G : BoundedMeasurableObs (Cfg3 L)) (p : Cfg3 L) :
    (killedOpKPow E B hB t G p) ^ 2 ≤
      killedOpKPow E B hB t 1 p * killedOpKPow E B hB t (G * G) p := by
  have hC : 0 ≤ killedOpKPow E B hB t 1 p :=
    killedOpKPow_nonneg E B hB t (fun _ => zero_le_one) p
  have hquad : ∀ s : ℝ, 0 ≤ killedOpKPow E B hB t (G * G) p -
      2 * s * killedOpKPow E B hB t G p + s ^ 2 * killedOpKPow E B hB t 1 p := by
    intro s
    have hsq_eq : (G - s • (1 : BoundedMeasurableObs (Cfg3 L))) *
        (G - s • (1 : BoundedMeasurableObs (Cfg3 L))) =
        (G * G) - (2 * s) • G + (s ^ 2) • (1 : BoundedMeasurableObs (Cfg3 L)) := by
      ext q
      change (G q - s * 1) * (G q - s * 1) = G q * G q - (2 * s) * G q + s ^ 2 * 1
      ring
    have hnn : 0 ≤ killedOpKPow E B hB t
        ((G - s • (1 : BoundedMeasurableObs (Cfg3 L))) *
          (G - s • (1 : BoundedMeasurableObs (Cfg3 L)))) p :=
      killedOpKPow_nonneg E B hB t (fun q => mul_self_nonneg _) p
    rw [hsq_eq, killedOpKPow_add, killedOpKPow_sub, killedOpKPow_smul, killedOpKPow_smul] at hnn
    change 0 ≤ killedOpKPow E B hB t (G * G) p - (2 * s) * killedOpKPow E B hB t G p +
      s ^ 2 * killedOpKPow E B hB t 1 p at hnn
    linarith
  have hres := sq_le_mul_of_quad_nonneg hC hquad
  linarith

/-- **Schur `L²` Contraction from Survival Bound `K_B^t 1 ≤ c`:**
If `0 ≤ c` and `∀ p, killedOpKPow E B hB t 1 p ≤ c`, then for EVERY `G`:
  `l2NormSq (threeSliceLaw E) (killedOpKPow E B hB t G) ≤ c ^ 2 * l2NormSq (threeSliceLaw E) G`. -/
theorem killedOpKPow_l2NormSq_le_of_survival (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B : Set (Cfg3 L)) (hB : MeasurableSet B) (t : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hsurv : ∀ p, killedOpKPow E B hB t 1 p ≤ c)
    (G : BoundedMeasurableObs (Cfg3 L)) :
    l2NormSq (threeSliceLaw E) (killedOpKPow E B hB t G) ≤
      c ^ 2 * l2NormSq (threeSliceLaw E) G := by
  have h1 : l2NormSq (threeSliceLaw E) (killedOpKPow E B hB t G) ≤
      c * l2Inner (threeSliceLaw E) 1 (killedOpKPow E B hB t (G * G)) := by
    unfold l2NormSq l2Inner
    rw [← integral_const_mul]
    simp_rw [sq]
    refine integral_mono ((killedOpKPow E B hB t G * killedOpKPow E B hB t G).integrable (threeSliceLaw E))
      (((1 : BoundedMeasurableObs (Cfg3 L)) * killedOpKPow E B hB t (G * G)).integrable (threeSliceLaw E) |>.const_mul c)
      fun p => ?_
    change (killedOpKPow E B hB t G p) * (killedOpKPow E B hB t G p) ≤
      c * (1 * killedOpKPow E B hB t (G * G) p)
    rw [one_mul, ← sq]
    have hnn : 0 ≤ killedOpKPow E B hB t (G * G) p :=
      killedOpKPow_nonneg E B hB t (G := G * G) (fun q => mul_self_nonneg (G q)) p
    exact (killedOpKPow_sq_le E B hB t G p).trans (mul_le_mul_of_nonneg_right (hsurv p) hnn)
  rw [killedOpKPow_selfAdjoint] at h1
  have h2 : l2Inner (threeSliceLaw E) (killedOpKPow E B hB t 1) (G * G) ≤
      c * l2NormSq (threeSliceLaw E) G := by
    unfold l2Inner l2NormSq
    rw [← integral_const_mul]
    simp_rw [sq]
    refine integral_mono ((killedOpKPow E B hB t 1 * (G * G)).integrable (threeSliceLaw E))
      ((G * G).integrable (threeSliceLaw E) |>.const_mul c) fun p => ?_
    change killedOpKPow E B hB t 1 p * (G p * G p) ≤ c * (G p * G p)
    exact mul_le_mul_of_nonneg_right (hsurv p) (mul_self_nonneg (G p))
  calc l2NormSq (threeSliceLaw E) (killedOpKPow E B hB t G)
      ≤ c * l2Inner (threeSliceLaw E) (killedOpKPow E B hB t 1) (G * G) := h1
    _ ≤ c * (c * l2NormSq (threeSliceLaw E) G) := mul_le_mul_of_nonneg_left h2 hc
    _ = c ^ 2 * l2NormSq (threeSliceLaw E) G := by ring

end SchurContraction

-- ============================================================================
-- Section 3: Self-Adjoint Log-Convexity & Sharp Survival-to-Variational Bound
-- ============================================================================

section SurvivalToVariational

/-- `L²` Cauchy–Schwarz on `threeSliceLaw E` for `BoundedMeasurableObs`. -/
private lemma l2Inner_sq_le_l2NormSq_mul (E : PrincipalEigenpair (spatialTorus3D L) β)
    (F G : BoundedMeasurableObs (Cfg3 L)) :
    (l2Inner (threeSliceLaw E) F G) ^ 2 ≤
      l2NormSq (threeSliceLaw E) F * l2NormSq (threeSliceLaw E) G := by
  have hC : 0 ≤ l2NormSq (threeSliceLaw E) G :=
    integral_nonneg fun p => sq_nonneg (G p)
  have hquad : ∀ s : ℝ, 0 ≤ l2NormSq (threeSliceLaw E) F -
      2 * s * l2Inner (threeSliceLaw E) F G + s ^ 2 * l2NormSq (threeSliceLaw E) G := by
    intro s
    have hnn : 0 ≤ ∫ p, (F p - s * G p) ^ 2 ∂(threeSliceLaw E) :=
      integral_nonneg fun p => sq_nonneg _
    have hexp : ∫ p, (F p - s * G p) ^ 2 ∂(threeSliceLaw E) =
        l2NormSq (threeSliceLaw E) F - 2 * s * l2Inner (threeSliceLaw E) F G +
          s ^ 2 * l2NormSq (threeSliceLaw E) G := by
      have hpt : (fun p => (F p - s * G p) ^ 2) =
          fun p => ((F * F) p - 2 * s * (F * G) p) + s ^ 2 * (G * G) p := by
        funext p; change (F p - s * G p) ^ 2 = F p * F p - 2 * s * (F p * G p) + s ^ 2 * (G p * G p); ring
      have hi1 : Integrable (fun p => (F * F) p) (threeSliceLaw E) := (F * F).integrable _
      have hi2 : Integrable (fun p => 2 * s * (F * G) p) (threeSliceLaw E) := ((F * G).integrable _).const_mul (2 * s)
      have hi12 : Integrable (fun p => (F * F) p - 2 * s * (F * G) p) (threeSliceLaw E) := hi1.sub hi2
      have hi3 : Integrable (fun p => s ^ 2 * (G * G) p) (threeSliceLaw E) := ((G * G).integrable _).const_mul (s ^ 2)
      rw [hpt, integral_add hi12 hi3, integral_sub hi1 hi2, integral_const_mul, integral_const_mul]
      unfold l2NormSq l2Inner
      simp only [sq]; rfl
    linarith
  have hres := sq_le_mul_of_quad_nonneg hC hquad
  linarith

/-- Self-adjoint log-convexity of `a n := l2NormSq (threeSliceLaw E) (killedOpKPow E B hB n G)`:
`a (n + 1) ^ 2 ≤ a n * a (n + 2)` for every `n : ℕ`. -/
lemma killedOpKPow_l2NormSq_log_convex (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B : Set (Cfg3 L)) (hB : MeasurableSet B) (G : BoundedMeasurableObs (Cfg3 L)) (n : ℕ) :
    (l2NormSq (threeSliceLaw E) (killedOpKPow E B hB (n + 1) G)) ^ 2 ≤
      l2NormSq (threeSliceLaw E) (killedOpKPow E B hB n G) *
        l2NormSq (threeSliceLaw E) (killedOpKPow E B hB (n + 2) G) := by
  have heq : l2NormSq (threeSliceLaw E) (killedOpKPow E B hB (n + 1) G) =
      l2Inner (threeSliceLaw E) (killedOpKPow E B hB n G) (killedOpKPow E B hB (n + 2) G) := by
    have h1 : l2NormSq (threeSliceLaw E) (killedOpKPow E B hB (n + 1) G) =
        l2Inner (threeSliceLaw E) (killedOpKPow E B hB (n + 1) G) (killedOpKPow E B hB (n + 1) G) := by
      unfold l2NormSq l2Inner
      refine integral_congr_ae (Eventually.of_forall fun p => by dsimp only; rw [sq])
    rw [h1]
    change l2Inner (threeSliceLaw E) (killedOpK E B hB (killedOpKPow E B hB n G))
        (killedOpKPow E B hB (n + 1) G) =
      l2Inner (threeSliceLaw E) (killedOpKPow E B hB n G)
        (killedOpK E B hB (killedOpKPow E B hB (n + 1) G))
    exact (killedOpK_selfAdjoint E B hB _ _).symm
  rw [heq]
  exact l2Inner_sq_le_l2NormSq_mul E _ _

/-- Pure real-sequence log-convexity lemma (zero division by zero):
if `∀ n, 0 ≤ a n` and `∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2)`, then
`∀ t, a 1 ^ (t + 1) ≤ a 0 ^ t * a (t + 1)`. -/
private lemma log_convex_pow_le {a : ℕ → ℝ} (hnn : ∀ n, 0 ≤ a n)
    (hlc : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2)) :
    ∀ t : ℕ, a 1 ^ (t + 1) ≤ a 0 ^ t * a (t + 1) := by
  have hstep : ∀ m : ℕ, a 1 * a m ≤ a 0 * a (m + 1) := by
    intro m
    induction m with
    | zero => rw [mul_comm]
    | succ k ih =>
        by_cases hk : a (k + 1) = 0
        · rw [hk, mul_zero]; exact mul_nonneg (hnn 0) (hnn (k + 2))
        · have hkpos : 0 < a (k + 1) := lt_of_le_of_ne (hnn (k + 1)) (Ne.symm hk)
          have hmul : (a 1 * a (k + 1)) * a (k + 1) ≤ (a 0 * a (k + 2)) * a (k + 1) := by
            calc (a 1 * a (k + 1)) * a (k + 1)
                = a 1 * (a (k + 1) ^ 2) := by ring
              _ ≤ a 1 * (a k * a (k + 2)) := mul_le_mul_of_nonneg_left (hlc k) (hnn 1)
              _ = (a 1 * a k) * a (k + 2) := by ring
              _ ≤ (a 0 * a (k + 1)) * a (k + 2) := mul_le_mul_of_nonneg_right ih (hnn (k + 2))
              _ = (a 0 * a (k + 2)) * a (k + 1) := by ring
          exact le_of_mul_le_mul_right hmul hkpos
  intro t
  induction t with
  | zero => simp
  | succ k ih =>
      calc a 1 ^ (k + 2) = a 1 ^ (k + 1) * a 1 := by ring
        _ ≤ (a 0 ^ k * a (k + 1)) * a 1 := mul_le_mul_of_nonneg_right ih (hnn 1)
        _ = a 0 ^ k * (a 1 * a (k + 1)) := by ring
        _ ≤ a 0 ^ k * (a 0 * a (k + 2)) :=
            mul_le_mul_of_nonneg_left (hstep (k + 1)) (pow_nonneg (hnn 0) k)
        _ = a 0 ^ (k + 1) * a (k + 2) := by ring

/-- **MAIN THEOREM 1 (Sharp Survival-to-Variational Lower Bound, All `t ≥ 1`):**
For ANY measurable `B` with `0 < (threeSliceLaw E).real B`, ANY `t ≥ 1`, and ANY `0 ≤ q ≤ 1`,
if `∀ p, killedOpKPow E B hB t 1 p ≤ 1 - q`, then:
  `1 - (1 - q) ^ ((1 : ℝ) / (t : ℝ)) ≤ killedLambdaK E B`. -/
theorem killedLambdaK_ge_one_sub_rpow_of_survival
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B : Set (Cfg3 L)) (hB : MeasurableSet B) (hB_pos : 0 < (threeSliceLaw E).real B)
    {t : ℕ} (ht : 1 ≤ t) {q : ℝ} (_hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hsurv : ∀ p, killedOpKPow E B hB t 1 p ≤ 1 - q) :
    1 - (1 - q) ^ ((1 : ℝ) / (t : ℝ)) ≤ killedLambdaK E B := by
  set c := 1 - q
  have hc0 : 0 ≤ c := by linarith
  -- Nonemptiness of the Rayleigh-quotient set witnessed by `1_B`
  have hne : ({r : ℝ | ∃ G : BoundedMeasurableObs (Cfg3 L),
      (∀ p, p ∉ B → G p = 0) ∧
      0 < ∫ p, (G p) ^ 2 ∂(threeSliceLaw E) ∧
      r = dirichletK E G / ∫ p, (G p) ^ 2 ∂(threeSliceLaw E)}).Nonempty := by
    have hsq : ∫ p, (indThreeSliceObs B hB p) ^ 2 ∂(threeSliceLaw E) = (threeSliceLaw E).real B := by
      have hrew : (fun p : Cfg3 L => (indThreeSliceObs B hB p) ^ 2) =
          B.indicator (fun _ => (1 : ℝ)) := by
        funext p; by_cases hp : p ∈ B <;> simp [indThreeSliceObs_apply, hp]
      rw [hrew, integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]
    exact ⟨_, indThreeSliceObs B hB, fun p hp => by simp [indThreeSliceObs_apply, hp],
      by rw [hsq]; exact hB_pos, rfl⟩
  unfold killedLambdaK
  refine le_csInf hne ?_
  rintro r ⟨G, hsupp, hGpos, rfl⟩
  set a : ℕ → ℝ := fun n => l2NormSq (threeSliceLaw E) (killedOpKPow E B hB n G)
  have ha_nn : ∀ n, 0 ≤ a n := fun n => integral_nonneg fun p => sq_nonneg _
  have ha0_eq : a 0 = ∫ p, (G p) ^ 2 ∂(threeSliceLaw E) := by
    dsimp only [a, killedOpKPow]
    rw [restrictObs_eq_self_of_supp B hB hsupp]; rfl
  have ha0_pos : 0 < a 0 := by rwa [ha0_eq]
  -- By log-convexity + Schur `L²` contraction: `a 1 ^ t ≤ c ^ 2 * a 0 ^ t`
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hat_le : a t ≤ c ^ 2 * a 0 := by
    have hsch := killedOpKPow_l2NormSq_le_of_survival E B hB t hc0 hsurv G
    have hGeq : l2NormSq (threeSliceLaw E) G = a 0 := ha0_eq.symm
    rwa [hGeq] at hsch
  have ha1_pow : a 1 ^ t ≤ (c ^ 2) * (a 0 ^ t) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    have hlc := log_convex_pow_le ha_nn (killedOpKPow_l2NormSq_log_convex E B hB G) k
    calc a 1 ^ (k + 1) ≤ a 0 ^ k * a (k + 1) := hlc
      _ ≤ a 0 ^ k * (c ^ 2 * a 0) := mul_le_mul_of_nonneg_left hat_le (pow_nonneg ha0_pos.le k)
      _ = c ^ 2 * a 0 ^ (k + 1) := by ring
  -- Take `t`-th roots: `a 1 ≤ c ^ (2 / t) * a 0` ⇒ `√(a 1) ≤ c ^ (1 / t) * √(a 0)`
  have ha1_div : (a 1 / a 0) ^ t ≤ c ^ 2 := by
    rw [div_pow, div_le_iff₀ (pow_pos ha0_pos t)]
    exact ha1_pow
  have hinner_le : l2Inner (threeSliceLaw E) G (pathShiftSym E G) ≤
      c ^ ((1 : ℝ) / (t : ℝ)) * a 0 := by
    have hKeq : l2Inner (threeSliceLaw E) G (pathShiftSym E G) =
        l2Inner (threeSliceLaw E) G (killedOpKPow E B hB 1 G) := by
      have h1G : killedOpKPow E B hB 1 G = restrictObs B hB (pathShiftSym E G) := by
        simp only [killedOpKPow, killedOpK, restrictObs_eq_self_of_supp B hB hsupp]
      rw [h1G]
      unfold l2Inner
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      change G p * pathShiftSym E G p = G p * restrictObs B hB (pathShiftSym E G) p
      by_cases hp : p ∈ B
      · simp [restrictObs_apply, hp]
      · simp [restrictObs_apply, hp, hsupp p hp]
    rw [hKeq]
    have hcs := l2Inner_sq_le_l2NormSq_mul E G (killedOpKPow E B hB 1 G)
    have hGeq : l2NormSq (threeSliceLaw E) G = a 0 := ha0_eq.symm
    rw [hGeq] at hcs
    -- From `(a 1 / a 0) ^ t ≤ c ^ 2`, deduce `a 1 / a 0 ≤ (c ^ (1 / t)) ^ 2`
    have hratio : a 1 / a 0 ≤ (c ^ ((1 : ℝ) / (t : ℝ))) ^ 2 := by
      have hr_nn : 0 ≤ a 1 / a 0 := div_nonneg (ha_nn 1) ha0_pos.le
      have hcpow_nn : 0 ≤ c ^ ((1 : ℝ) / (t : ℝ)) := Real.rpow_nonneg hc0 _
      have hpow_eq : ((c ^ ((1 : ℝ) / (t : ℝ))) ^ 2) ^ t = c ^ 2 := by
        rw [← pow_mul, mul_comm 2 t, pow_mul, ← Real.rpow_natCast (c ^ ((1 : ℝ) / (t : ℝ))) t,
          ← Real.rpow_mul hc0, one_div_mul_cancel ht_pos.ne', Real.rpow_one]
      have hle_pow : (a 1 / a 0) ^ t ≤ ((c ^ ((1 : ℝ) / (t : ℝ))) ^ 2) ^ t := by
        rwa [hpow_eq]
      by_contra hlt
      push Not at hlt
      have hstrict : ((c ^ ((1 : ℝ) / (t : ℝ))) ^ 2) ^ t < (a 1 / a 0) ^ t :=
        pow_lt_pow_left₀ hlt (sq_nonneg _) (by omega)
      linarith
    have ha1_le : a 1 ≤ (c ^ ((1 : ℝ) / (t : ℝ))) ^ 2 * a 0 := (div_le_iff₀ ha0_pos).mp hratio
    have hsq_le : (l2Inner (threeSliceLaw E) G (killedOpKPow E B hB 1 G)) ^ 2 ≤
        (c ^ ((1 : ℝ) / (t : ℝ)) * a 0) ^ 2 := by
      calc (l2Inner (threeSliceLaw E) G (killedOpKPow E B hB 1 G)) ^ 2
          ≤ a 0 * a 1 := hcs
        _ ≤ a 0 * ((c ^ ((1 : ℝ) / (t : ℝ))) ^ 2 * a 0) :=
            mul_le_mul_of_nonneg_left ha1_le ha0_pos.le
        _ = (c ^ ((1 : ℝ) / (t : ℝ)) * a 0) ^ 2 := by ring
    have hcpow_nn : 0 ≤ c ^ ((1 : ℝ) / (t : ℝ)) * a 0 :=
      mul_nonneg (Real.rpow_nonneg hc0 _) ha0_pos.le
    nlinarith [sq_nonneg (l2Inner (threeSliceLaw E) G (killedOpKPow E B hB 1 G) -
      c ^ ((1 : ℝ) / (t : ℝ)) * a 0),
      sq_nonneg (l2Inner (threeSliceLaw E) G (killedOpKPow E B hB 1 G) +
      c ^ ((1 : ℝ) / (t : ℝ)) * a 0)]
  -- Conclude `(dirichletK E G) / a 0 ≥ 1 - c ^ (1 / t)`
  have hdir_eq : dirichletK E G = a 0 - l2Inner (threeSliceLaw E) G (pathShiftSym E G) := by
    unfold dirichletK l2Inner
    rw [ha0_eq]
    have hpt : (fun p : Cfg3 L => G p * (G p - pathShiftSym E G p)) =
        fun p => (G * G) p - (G * pathShiftSym E G) p := by
      funext p; change G p * (G p - pathShiftSym E G p) = G p * G p - G p * pathShiftSym E G p; ring
    rw [hpt, integral_sub ((G * G).integrable _) ((G * pathShiftSym E G).integrable _)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change G p * G p = G p ^ 2; rw [sq]
  rw [← ha0_eq, hdir_eq, le_div_iff₀ ha0_pos]
  linarith

/-- Sharp elementary bound: for `0 ≤ q ≤ 1` and `1 ≤ t`, `q / t ≤ 1 - (1 - q) ^ (1 / t)`. -/
lemma div_le_one_sub_rpow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {t : ℕ} (ht : 1 ≤ t) :
    q / (t : ℝ) ≤ 1 - (1 - q) ^ ((1 : ℝ) / (t : ℝ)) := by
  set r := (1 - q) ^ ((1 : ℝ) / (t : ℝ))
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by linarith) _
  have hr1 : r ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) (by positivity)
  have hrt : r ^ t = 1 - q := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), one_div_mul_cancel ht_pos.ne',
      Real.rpow_one]
  -- `q = 1 - r ^ t = (1 - r) * ∑_{k < t} r ^ k ≤ (1 - r) * t`
  have hgeom : (1 - r) * ∑ k ∈ Finset.range t, r ^ k = 1 - r ^ t := by
    have h := mul_geom_sum r t
    linarith
  have hsum_le : ∑ k ∈ Finset.range t, r ^ k ≤ (t : ℝ) := by
    calc ∑ k ∈ Finset.range t, r ^ k
        ≤ ∑ _k ∈ Finset.range t, (1 : ℝ) := Finset.sum_le_sum fun k _ => pow_le_one₀ hr0 hr1
      _ = (t : ℝ) := by simp
  have hq_le : q ≤ (1 - r) * (t : ℝ) := by
    calc q = 1 - r ^ t := by linarith
      _ = (1 - r) * ∑ k ∈ Finset.range t, r ^ k := hgeom.symm
      _ ≤ (1 - r) * (t : ℝ) := mul_le_mul_of_nonneg_left hsum_le (by linarith)
  exact (div_le_iff₀ ht_pos).mpr hq_le

/-- **Order-`a` Scaling Corollary (`seq 3864`):**
If `t ≥ 1`, `(t : ℝ) ≤ C_t / a`, `0 < q₀ ≤ q ≤ 1`, `0 < a`, `0 < C_t`, `0 < μ(B)`, and
`K_B^t 1 ≤ 1 - q`, then `(q₀ / C_t) * a ≤ killedLambdaK E B`. -/
theorem killedLambdaK_ge_order_a_of_survival
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B : Set (Cfg3 L)) (hB : MeasurableSet B) (hB_pos : 0 < (threeSliceLaw E).real B)
    {t : ℕ} (ht : 1 ≤ t) {a C_t q₀ q : ℝ}
    (ha : 0 < a) (hCt : 0 < C_t) (ht_ub : (t : ℝ) ≤ C_t / a)
    (hq₀ : 0 < q₀) (hq_ge : q₀ ≤ q) (hq1 : q ≤ 1)
    (hsurv : ∀ p, killedOpKPow E B hB t 1 p ≤ 1 - q) :
    (q₀ / C_t) * a ≤ killedLambdaK E B := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := killedLambdaK_ge_one_sub_rpow_of_survival E B hB hB_pos ht (by linarith) hq1 hsurv
  have h2 := div_le_one_sub_rpow (by linarith) hq1 ht
  have h3 : (q₀ / C_t) * a ≤ q / (t : ℝ) := by
    have hta : (t : ℝ) * a ≤ C_t := (le_div_iff₀ ha).mp ht_ub
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hCt ht_pos]
    calc q₀ * a * (t : ℝ) = q₀ * ((t : ℝ) * a) := by ring
      _ ≤ q₀ * C_t := mul_le_mul_of_nonneg_left hta hq₀.le
      _ ≤ q * C_t := mul_le_mul_of_nonneg_right hq_ge hCt.le
  exact h3.trans (h2.trans h1)

end SurvivalToVariational

-- ============================================================================
-- Section 4: Exact 2-Step Escape Bound & Finite-Scale Centered-Collar Instance
-- ============================================================================

section TwoStepEscapeAndLocalCollar

/-- **Exact 2-Step Middle-Slice Escape Bound:**
For ANY measurable `B_slice : Set (Cfg L)`, `B := Y0 ⁻¹' B_slice`, and `G_slice := B_sliceᶜ`:
  `killedOpKPow E B hB 2 1 p ≤ 1 - (1 / 4) * (P(1_{G_slice})(p.1.1) + P(1_{G_slice})(p.2))`. -/
theorem killedOpKPow_two_one_le_middleSlice
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B_slice : Set (Cfg L)) (hBs : MeasurableSet B_slice) (p : Cfg3 L) :
    let B : Set (Cfg3 L) := Y0 ⁻¹' B_slice
    let hB : MeasurableSet B := (measurable_snd.comp measurable_fst) hBs
    killedOpKPow E B hB 2 1 p ≤
      1 - (1 / 4 : ℝ) *
        (doobMarkovOp E (indObs B_sliceᶜ hBs.compl) p.1.1 +
          doobMarkovOp E (indObs B_sliceᶜ hBs.compl) p.2) := by
  intro B hB
  -- Compute `K_B 1`: `K_B 1 q = 1_B(q) * (1/2) * (1_{B_slice}(q.1.1) + 1_{B_slice}(q.2))`
  have hKB1_eq : ∀ q : Cfg3 L,
      killedOpKPow E B hB 1 1 q =
        B.indicator (fun r => (1 / 2 : ℝ) *
          (B_slice.indicator (fun _ => (1 : ℝ)) r.1.1 +
            B_slice.indicator (fun _ => (1 : ℝ)) r.2)) q := by
    intro q
    simp only [killedOpKPow, killedOpK, restrictObs_idem]
    have h1B : restrictObs B hB (1 : BoundedMeasurableObs (Cfg3 L)) = indThreeSliceObs B hB := by
      ext r; by_cases hr : r ∈ B <;> simp [restrictObs_apply, indThreeSliceObs_apply, hr]
    rw [h1B]
    by_cases hq : q ∈ B
    · simp only [restrictObs_apply, Set.indicator_of_mem hq]
      exact pathShiftSym_ind_middleSlice E B_slice hBs q
    · simp only [restrictObs_apply, Set.indicator_of_notMem hq]
  have hKB1_le_fwd : ∀ q : Cfg3 L,
      killedOpKPow E B hB 1 1 q ≤ 1 - (1 / 2 : ℝ) * indObs B_sliceᶜ hBs.compl q.2 := by
    intro q
    rw [hKB1_eq q]
    by_cases hq : q ∈ B
    · rw [Set.indicator_of_mem hq]
      have h1 : B_slice.indicator (fun _ => (1 : ℝ)) q.1.1 ≤ 1 := by
        by_cases h : q.1.1 ∈ B_slice <;> simp [h]
      have h2 : B_slice.indicator (fun _ => (1 : ℝ)) q.2 + indObs B_sliceᶜ hBs.compl q.2 = 1 := by
        by_cases h : q.2 ∈ B_slice <;> simp [indObs_apply, h]
      linarith
    · rw [Set.indicator_of_notMem hq]
      have h2 : indObs B_sliceᶜ hBs.compl q.2 ≤ 1 := by
        by_cases h : q.2 ∈ B_sliceᶜ <;> simp [indObs_apply, h]
      linarith
  have hKB1_le_bwd : ∀ q : Cfg3 L,
      killedOpKPow E B hB 1 1 q ≤ 1 - (1 / 2 : ℝ) * indObs B_sliceᶜ hBs.compl q.1.1 := by
    intro q
    rw [hKB1_eq q]
    by_cases hq : q ∈ B
    · rw [Set.indicator_of_mem hq]
      have h1 : B_slice.indicator (fun _ => (1 : ℝ)) q.2 ≤ 1 := by
        by_cases h : q.2 ∈ B_slice <;> simp [h]
      have h2 : B_slice.indicator (fun _ => (1 : ℝ)) q.1.1 + indObs B_sliceᶜ hBs.compl q.1.1 = 1 := by
        by_cases h : q.1.1 ∈ B_slice <;> simp [indObs_apply, h]
      linarith
    · rw [Set.indicator_of_notMem hq]
      have h2 : indObs B_sliceᶜ hBs.compl q.1.1 ≤ 1 := by
        by_cases h : q.1.1 ∈ B_sliceᶜ <;> simp [indObs_apply, h]
      linarith
  -- Step 2: bound `K_B^2 1 p = 1_B(p) * (1/2) * (S(K_B 1)(p) + S*(K_B 1)(p))`
  have hfwd : pathShiftFwd E (killedOpKPow E B hB 1 1) p ≤
      1 - (1 / 2 : ℝ) * doobMarkovOp E (indObs B_sliceᶜ hBs.compl) p.2 := by
    rw [pathShiftFwd_eq_integral_doobKernelK]
    have hPeq : doobMarkovOp E (indObs B_sliceᶜ hBs.compl) p.2 =
        ∫ V, indObs B_sliceᶜ hBs.compl V ∂(doobKernelK E p.2) :=
      (integral_doobKernelK E (indObs B_sliceᶜ hBs.compl) p.2).symm
    rw [hPeq]
    have hR : 1 - (1 / 2 : ℝ) * ∫ V, indObs B_sliceᶜ hBs.compl V ∂(doobKernelK E p.2) =
        ∫ V, (1 - (1 / 2 : ℝ) * indObs B_sliceᶜ hBs.compl V) ∂(doobKernelK E p.2) := by
      rw [integral_sub (integrable_const _) (((indObs B_sliceᶜ hBs.compl).integrable _).const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul]
    rw [hR]
    refine integral_mono ((sliceFwdObs (killedOpKPow E B hB 1 1) p.1.2 p.2).integrable _)
      ((integrable_const _).sub (((indObs B_sliceᶜ hBs.compl).integrable _).const_mul _)) fun V => ?_
    exact hKB1_le_fwd ((p.1.2, p.2), V)
  have hbwd : pathShiftBwd E (killedOpKPow E B hB 1 1) p ≤
      1 - (1 / 2 : ℝ) * doobMarkovOp E (indObs B_sliceᶜ hBs.compl) p.1.1 := by
    rw [pathShiftBwd_eq_integral_doobKernelK]
    have hPeq : doobMarkovOp E (indObs B_sliceᶜ hBs.compl) p.1.1 =
        ∫ W, indObs B_sliceᶜ hBs.compl W ∂(doobKernelK E p.1.1) :=
      (integral_doobKernelK E (indObs B_sliceᶜ hBs.compl) p.1.1).symm
    rw [hPeq]
    have hR : 1 - (1 / 2 : ℝ) * ∫ W, indObs B_sliceᶜ hBs.compl W ∂(doobKernelK E p.1.1) =
        ∫ W, (1 - (1 / 2 : ℝ) * indObs B_sliceᶜ hBs.compl W) ∂(doobKernelK E p.1.1) := by
      rw [integral_sub (integrable_const _) (((indObs B_sliceᶜ hBs.compl).integrable _).const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul]
    rw [hR]
    refine integral_mono ((sliceBwdObs (killedOpKPow E B hB 1 1) p.1.1 p.1.2).integrable _)
      ((integrable_const _).sub (((indObs B_sliceᶜ hBs.compl).integrable _).const_mul _)) fun W => ?_
    exact hKB1_le_bwd ((W, p.1.1), p.1.2)
  have hK2_le : killedOpKPow E B hB 2 1 p ≤ pathShiftSym E (killedOpKPow E B hB 1 1) p := by
    have h1 : killedOpKPow E B hB 2 1 p =
        restrictObs B hB (pathShiftSym E (killedOpKPow E B hB 1 1)) p := by
      change restrictObs B hB (pathShiftSym E (restrictObs B hB (killedOpKPow E B hB 1 1))) p = _
      have hres : restrictObs B hB (killedOpKPow E B hB 1 1) = killedOpKPow E B hB 1 1 := by
        simp only [killedOpKPow, killedOpK, restrictObs_idem]
      rw [hres]
    rw [h1]
    by_cases hp : p ∈ B
    · simp [restrictObs_apply, hp]
    · simp only [restrictObs_apply, Set.indicator_of_notMem hp]
      exact pathShiftSym_nonneg E (killedOpKPow_nonneg E B hB 1 (fun _ => zero_le_one)) p
  rw [pathShiftSym_apply] at hK2_le
  linarith

/-- **2-Step Local Escape Corollary:**
If `∀ U, q_esc ≤ doobMarkovOp E (indObs B_sliceᶜ hBs.compl) U` (`0 ≤ q_esc ≤ 1`) and
`0 < (threeSliceLaw E).real (Y0 ⁻¹' B_slice)`, then:
  `q_esc / 4 ≤ 1 - (1 - q_esc / 2) ^ (1 / 2) ≤ killedLambdaK E (Y0 ⁻¹' B_slice)`. -/
theorem killedLambdaK_ge_of_oneStep_doob_escape
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B_slice : Set (Cfg L)) (hBs : MeasurableSet B_slice)
    (hB_pos : 0 < (threeSliceLaw E).real (Y0 ⁻¹' B_slice))
    {q_esc : ℝ} (hq0 : 0 ≤ q_esc) (hq1 : q_esc ≤ 1)
    (hesc : ∀ U, q_esc ≤ doobMarkovOp E (indObs B_sliceᶜ hBs.compl) U) :
    q_esc / 4 ≤ 1 - (1 - q_esc / 2) ^ ((1 : ℝ) / (2 : ℕ)) ∧
    1 - (1 - q_esc / 2) ^ ((1 : ℝ) / (2 : ℕ)) ≤ killedLambdaK E (Y0 ⁻¹' B_slice) := by
  let B : Set (Cfg3 L) := Y0 ⁻¹' B_slice
  let hB : MeasurableSet B := (measurable_snd.comp measurable_fst) hBs
  have hsurv : ∀ p, killedOpKPow E B hB 2 1 p ≤ 1 - q_esc / 2 := fun p => by
    have h2 := killedOpKPow_two_one_le_middleSlice E B_slice hBs p
    have h1 := hesc p.1.1
    have h3 := hesc p.2
    linarith
  have hvar := killedLambdaK_ge_one_sub_rpow_of_survival E B hB hB_pos
    (by omega : 1 ≤ 2) (by linarith : 0 ≤ q_esc / 2) (by linarith : q_esc / 2 ≤ 1) hsurv
  have hel := div_le_one_sub_rpow (by linarith : 0 ≤ q_esc / 2) (by linarith : q_esc / 2 ≤ 1)
    (by omega : 1 ≤ 2)
  have hdiv : (q_esc / 2) / (2 : ℕ) = q_esc / 4 := by norm_num; ring
  rw [hdiv] at hel
  exact ⟨hel, hvar⟩

/-- **Finite-Scale 1-Step Doob Minorization Baseline (Explicit Global Density Ratio):**
For ANY measurable `G_slice : Set (Cfg L)` and ANY `Mψ > 0` with `∀ U, |E.ψ0 U| ≤ Mψ`:
  `(kernelCMin (spatialTorus3D L) |β| / kernelCMax (spatialTorus3D L) |β|) *
    (E.m_ψ / Mψ) * (sliceHaar (spatialTorus3D L) G_slice).toReal
    ≤ doobMarkovOp E (indObs G_slice hGs) U`.
NOTE: This finite-scale baseline loses the global factor `kernelCMin / kernelCMax = exp(-O(|β| L³))`
and is explicitly documented as a finite-volume sanity baseline only, NOT a physical continuum bound. -/
theorem doobMarkovOp_indObs_ge_finiteScale_baseline
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (G_slice : Set (Cfg L)) (hGs : MeasurableSet G_slice)
    {Mψ : ℝ} (hMψ_pos : 0 < Mψ) (hMψ : ∀ U, |E.ψ0 U| ≤ Mψ) (U : Cfg L) :
    (kernelCMin (spatialTorus3D L) |β| / kernelCMax (spatialTorus3D L) |β|) *
      (E.m_ψ / Mψ) * (sliceHaar (spatialTorus3D L) G_slice).toReal ≤
        doobMarkovOp E (indObs G_slice hGs) U := by
  have hψU_pos : 0 < E.ψ0 U := E.ψ0_pos U
  have hψU_le : E.ψ0 U ≤ Mψ := (le_abs_self _).trans (hMψ U)
  have hKmin_pos : 0 < kernelCMin (spatialTorus3D L) |β| := kernelCMin_pos _ _
  have hKmax_pos : 0 < kernelCMax (spatialTorus3D L) |β| := kernelCMax_pos _ _
  -- Exact upper bound `E.r0 * E.ψ0 U ≤ kernelCMax * Mψ` from `E.eigen`
  have hr0_ub : E.r0 * E.ψ0 U ≤ kernelCMax (spatialTorus3D L) |β| * Mψ := by
    have heig : ∫ V, wilsonTransferKernel (spatialTorus3D L) β U V * E.ψ0 V
        ∂(sliceHaar (spatialTorus3D L)) = E.r0 * E.ψ0 U :=
      congrFun (congrArg BoundedMeasurableObs.toFun E.eigen) U
    rw [← heig]
    have hpt : ∀ V, wilsonTransferKernel (spatialTorus3D L) β U V * E.ψ0 V ≤
        kernelCMax (spatialTorus3D L) |β| * Mψ := fun V =>
      mul_le_mul (wilsonTransferKernel_bounds_abs _ _ _ _).2 ((le_abs_self _).trans (hMψ V))
        (E.ψ0_pos V).le hKmax_pos.le
    calc ∫ V, wilsonTransferKernel (spatialTorus3D L) β U V * E.ψ0 V ∂(sliceHaar (spatialTorus3D L))
        ≤ ∫ _V, kernelCMax (spatialTorus3D L) |β| * Mψ ∂(sliceHaar (spatialTorus3D L)) :=
          integral_mono
            (Integrable.of_bound
              ((measurable_wilsonTransferKernel_comp (spatialTorus3D L) β measurable_const measurable_id).mul
                E.ψ0.measurable').aestronglyMeasurable
              (kernelCMax (spatialTorus3D L) |β| * Mψ)
              (Eventually.of_forall fun V => by
                rw [Real.norm_eq_abs, abs_of_pos (mul_pos (wilsonTransferKernel_pos _ _ _ _) (E.ψ0_pos V))]
                exact hpt V))
            (integrable_const _) hpt
      _ = kernelCMax (spatialTorus3D L) |β| * Mψ := by rw [integral_const, probReal_univ, one_smul]
  -- Exact lower bound on numerator `∫ K(U, V) * E.ψ0 V * 1_{G_slice}(V) ≥ Kmin * m_ψ * sliceHaar(G_slice)`
  have hnum_lb : kernelCMin (spatialTorus3D L) |β| * E.m_ψ *
      (sliceHaar (spatialTorus3D L) G_slice).toReal ≤
      ∫ V, wilsonTransferKernel (spatialTorus3D L) β U V *
        (E.ψ0 V * indObs G_slice hGs V) ∂(sliceHaar (spatialTorus3D L)) := by
    have hconst : kernelCMin (spatialTorus3D L) |β| * E.m_ψ *
        (sliceHaar (spatialTorus3D L) G_slice).toReal =
        ∫ V, G_slice.indicator (fun _ => kernelCMin (spatialTorus3D L) |β| * E.m_ψ) V
          ∂(sliceHaar (spatialTorus3D L)) := by
      rw [integral_indicator hGs, setIntegral_const, smul_eq_mul, mul_comm]; rfl
    rw [hconst]
    refine integral_mono ((integrable_const _).indicator hGs)
      (Integrable.of_bound
        ((measurable_wilsonTransferKernel_comp (spatialTorus3D L) β measurable_const measurable_id).mul
          (E.ψ0.measurable'.mul (indObs G_slice hGs).measurable')).aestronglyMeasurable
        (kernelCMax (spatialTorus3D L) |β| * Mψ)
        (Eventually.of_forall fun V => by
          have hind_nn : 0 ≤ indObs G_slice hGs V := indObs_nonneg G_slice hGs V
          have hind_le : indObs G_slice hGs V ≤ 1 := by
            by_cases hV : V ∈ G_slice <;> simp [indObs_apply, hV]
          rw [Real.norm_eq_abs, abs_of_nonneg
            (mul_nonneg (wilsonTransferKernel_pos _ _ _ _).le (mul_nonneg (E.ψ0_pos V).le hind_nn))]
          calc wilsonTransferKernel (spatialTorus3D L) β U V * (E.ψ0 V * indObs G_slice hGs V)
              ≤ kernelCMax (spatialTorus3D L) |β| * (Mψ * 1) :=
                mul_le_mul (wilsonTransferKernel_bounds_abs _ _ _ _).2
                  (mul_le_mul ((le_abs_self _).trans (hMψ V)) hind_le hind_nn hMψ_pos.le)
                  (mul_nonneg (E.ψ0_pos V).le hind_nn) hKmax_pos.le
            _ = kernelCMax (spatialTorus3D L) |β| * Mψ := by ring))
      fun V => ?_
    by_cases hV : V ∈ G_slice
    · simp only [Set.indicator_of_mem hV, indObs_apply, mul_one]
      exact mul_le_mul (wilsonTransferKernel_bounds_abs _ _ _ _).1 (E.ψ0_lower V)
        E.m_ψ_pos.le (wilsonTransferKernel_pos _ _ _ _).le
    · simp only [Set.indicator_of_notMem hV, indObs_apply, mul_zero, le_refl]
  -- Combine numerator lower bound and denominator upper bound
  have hdoob_eq : doobMarkovOp E (indObs G_slice hGs) U =
      (∫ V, wilsonTransferKernel (spatialTorus3D L) β U V *
        (E.ψ0 V * indObs G_slice hGs V) ∂(sliceHaar (spatialTorus3D L))) /
        (E.r0 * E.ψ0 U) := by
    change E.r0⁻¹ * (E.ψ0 U)⁻¹ *
      ∫ V, wilsonTransferKernel (spatialTorus3D L) β U V *
        (E.ψ0 V * indObs G_slice hGs V) ∂(sliceHaar (spatialTorus3D L)) = _
    rw [div_eq_inv_mul, mul_inv]
  rw [hdoob_eq]
  have hden_pos : 0 < E.r0 * E.ψ0 U := mul_pos E.r0_pos hψU_pos
  have hKmaxM_pos : 0 < kernelCMax (spatialTorus3D L) |β| * Mψ := mul_pos hKmax_pos hMψ_pos
  have hratio : (kernelCMin (spatialTorus3D L) |β| / kernelCMax (spatialTorus3D L) |β|) *
      (E.m_ψ / Mψ) * (sliceHaar (spatialTorus3D L) G_slice).toReal =
      (kernelCMin (spatialTorus3D L) |β| * E.m_ψ *
        (sliceHaar (spatialTorus3D L) G_slice).toReal) /
        (kernelCMax (spatialTorus3D L) |β| * Mψ) := by
    field_simp [hKmax_pos.ne', hMψ_pos.ne']
  rw [hratio]
  calc (kernelCMin (spatialTorus3D L) |β| * E.m_ψ *
          (sliceHaar (spatialTorus3D L) G_slice).toReal) /
          (kernelCMax (spatialTorus3D L) |β| * Mψ)
      ≤ (kernelCMin (spatialTorus3D L) |β| * E.m_ψ *
          (sliceHaar (spatialTorus3D L) G_slice).toReal) / (E.r0 * E.ψ0 U) :=
        div_le_div_of_nonneg_left
          (mul_nonneg (mul_nonneg hKmin_pos.le E.m_ψ_pos.le) ENNReal.toReal_nonneg)
          hden_pos hr0_ub
    _ ≤ (∫ V, wilsonTransferKernel (spatialTorus3D L) β U V *
          (E.ψ0 V * indObs G_slice hGs V) ∂(sliceHaar (spatialTorus3D L))) / (E.r0 * E.ψ0 U) :=
        div_le_div_of_nonneg_right hnum_lb hden_pos.le

/-- **Finite-Scale Actual Centered-Collar Strict Positivity of `killedLambdaK`:**
On the actual centered collar complement `B = (wilsonPlaqSetGoodExterior L (centeredCollarExteriorPlaqs L B m s j r) ε)ᶜ`,
whenever `ε > 0` and `0 < (threeSliceLaw E).real B`, `killedLambdaK E B` is strictly positive
(bounded below by `q_base / 4 > 0` from the 2-step Doob minorization baseline). -/
theorem actual_centeredCollar_killedLambdaK_pos_finiteScale
    {B_blk m : ℕ} {ε : ℝ} (hε : 0 < ε)
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (s : ShiftClass) (j : Fin m × Fin m × Fin m) (r : ℕ)
    (hbad_pos : 0 < (threeSliceLaw E).real
      (wilsonPlaqSetGoodExterior L
        (centeredCollarExteriorPlaqs L B_blk m s j r : Set (spatialTorus3D L).Plaq) ε)ᶜ) :
    0 < killedLambdaK E
      (wilsonPlaqSetGoodExterior L
        (centeredCollarExteriorPlaqs L B_blk m s j r : Set (spatialTorus3D L).Plaq) ε)ᶜ := by
  let Q : Set (spatialTorus3D L).Plaq := (centeredCollarExteriorPlaqs L B_blk m s j r : Set _)
  let G_slice : Set (Cfg L) := wilsonPlaqSetGoodSlice L Q ε
  let B_slice : Set (Cfg L) := G_sliceᶜ
  have hG_meas : MeasurableSet G_slice := by
    have hset : G_slice =
        ⋂ q ∈ Q, {U : Cfg L | 1 - halfReTr (plaqHolonomy (spatialTorus3D L) U q) ≤ ε} := by
      ext U; simp [G_slice, wilsonPlaqSetGoodSlice]
    rw [hset]
    refine MeasurableSet.biInter (Set.to_countable Q) fun q _ => ?_
    have hc : Continuous (fun U : Cfg L =>
        1 - halfReTr (plaqHolonomy (spatialTorus3D L) U q)) := by
      refine continuous_const.sub (continuous_halfReTr.comp ?_)
      unfold plaqHolonomy
      exact (((continuous_apply ((spatialTorus3D L).p0 q)).mul
        (continuous_apply ((spatialTorus3D L).p1 q))).mul
        (continuous_inv.comp (continuous_apply ((spatialTorus3D L).p2 q)))).mul
        (continuous_inv.comp (continuous_apply ((spatialTorus3D L).p3 q)))
    exact (isClosed_le hc continuous_const).measurableSet
  have hBs : MeasurableSet B_slice := hG_meas.compl
  obtain ⟨Mψ₀, hMψ₀⟩ := E.ψ0.bounded'
  set Mψ := max Mψ₀ E.m_ψ
  have hMψ_pos : 0 < Mψ := lt_of_lt_of_le E.m_ψ_pos (le_max_right _ _)
  have hMψ : ∀ U, |E.ψ0 U| ≤ Mψ := fun U => (hMψ₀ U).trans (le_max_left _ _)
  -- `sliceHaar G_slice > 0` (witnessed by `U ≡ 1` in the open interior)
  have hhaar_pos : 0 < (sliceHaar (spatialTorus3D L) G_slice).toReal := by
    have hgs := groundStateMeasure_wilsonPlaqSetGoodSlice_pos hε E Q
    by_contra h0
    have hzero : (sliceHaar (spatialTorus3D L) G_slice).toReal = 0 :=
      le_antisymm (not_lt.mp h0) ENNReal.toReal_nonneg
    have hmeas0 : sliceHaar (spatialTorus3D L) G_slice = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hzero |>.resolve_right (measure_ne_top _ _)
    have hgs0 : groundStateMeasure E G_slice = 0 := by
      unfold groundStateMeasure
      rw [withDensity_apply _ hG_meas, setLIntegral_measure_zero _ _ hmeas0]
    have : (groundStateMeasure E).real G_slice = 0 := by
      unfold Measure.real; rw [hgs0]; simp
    linarith
  set q_base := (kernelCMin (spatialTorus3D L) |β| / kernelCMax (spatialTorus3D L) |β|) *
    (E.m_ψ / Mψ) * (sliceHaar (spatialTorus3D L) G_slice).toReal
  have hq_pos : 0 < q_base := by
    have h1 := kernelCMin_pos (spatialTorus3D L) |β|
    have h2 := kernelCMax_pos (spatialTorus3D L) |β|
    have h3 := E.m_ψ_pos
    positivity
  have hq_le1 : q_base ≤ 1 := by
    have hKle : kernelCMin (spatialTorus3D L) |β| ≤ kernelCMax (spatialTorus3D L) |β| :=
      (wilsonTransferKernel_bounds_abs (spatialTorus3D L) β (fun _ => 1) (fun _ => 1)).1.trans
        (wilsonTransferKernel_bounds_abs (spatialTorus3D L) β (fun _ => 1) (fun _ => 1)).2
    have h1 : kernelCMin (spatialTorus3D L) |β| / kernelCMax (spatialTorus3D L) |β| ≤ 1 :=
      (div_le_one (kernelCMax_pos _ _)).mpr hKle
    have h2 : E.m_ψ / Mψ ≤ 1 := (div_le_one hMψ_pos).mpr (le_max_right _ _)
    have h3 : (sliceHaar (spatialTorus3D L) G_slice).toReal ≤ 1 := by
      have hle : sliceHaar (spatialTorus3D L) G_slice ≤ 1 := by
        simpa [measure_univ] using
          measure_mono (μ := sliceHaar (spatialTorus3D L)) (Set.subset_univ G_slice)
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
    have h12 : (kernelCMin (spatialTorus3D L) |β| / kernelCMax (spatialTorus3D L) |β|) *
        (E.m_ψ / Mψ) ≤ 1 := by
      calc (kernelCMin (spatialTorus3D L) |β| / kernelCMax (spatialTorus3D L) |β|) * (E.m_ψ / Mψ)
          ≤ 1 * 1 := mul_le_mul h1 h2 (div_nonneg E.m_ψ_pos.le hMψ_pos.le) zero_le_one
        _ = 1 := one_mul 1
    calc q_base ≤ 1 * 1 := mul_le_mul h12 h3 ENNReal.toReal_nonneg zero_le_one
      _ = 1 := one_mul 1
  have hesc : ∀ U, q_base ≤ doobMarkovOp E (indObs B_sliceᶜ hBs.compl) U := fun U => by
    have hcc : indObs B_sliceᶜ hBs.compl = indObs G_slice hG_meas := by
      ext V; simp [indObs_apply, B_slice]
    rw [hcc]
    exact doobMarkovOp_indObs_ge_finiteScale_baseline E G_slice hG_meas hMψ_pos hMψ U
  have hpre : (wilsonPlaqSetGoodExterior L Q ε)ᶜ = Y0 ⁻¹' B_slice := rfl
  have hres := killedLambdaK_ge_of_oneStep_doob_escape E B_slice hBs
    (by rwa [← hpre]) hq_pos.le hq_le1 hesc
  rw [hpre]
  linarith [hres.1, hres.2]

end TwoStepEscapeAndLocalCollar

end

end MathIR.YM.SU2KilledSurvivalToVariational

#print axioms MathIR.YM.SU2KilledSurvivalToVariational.killedOpKPow_sq_le
#print axioms MathIR.YM.SU2KilledSurvivalToVariational.killedOpKPow_l2NormSq_le_of_survival
#print axioms MathIR.YM.SU2KilledSurvivalToVariational.killedOpKPow_l2NormSq_log_convex
#print axioms MathIR.YM.SU2KilledSurvivalToVariational.killedLambdaK_ge_one_sub_rpow_of_survival
#print axioms MathIR.YM.SU2KilledSurvivalToVariational.div_le_one_sub_rpow
#print axioms MathIR.YM.SU2KilledSurvivalToVariational.killedLambdaK_ge_order_a_of_survival
#print axioms MathIR.YM.SU2KilledSurvivalToVariational.killedOpKPow_two_one_le_middleSlice
#print axioms MathIR.YM.SU2KilledSurvivalToVariational.killedLambdaK_ge_of_oneStep_doob_escape
#print axioms MathIR.YM.SU2KilledSurvivalToVariational.doobMarkovOp_indObs_ge_finiteScale_baseline
#print axioms MathIR.YM.SU2KilledSurvivalToVariational.actual_centeredCollar_killedLambdaK_pos_finiteScale
