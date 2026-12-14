import MathIR.YM.WilsonTimeMomentCertificate
import MathIR.YM.SU2WilsonWindingBlockVariance

/-!
# Lag amplification from the first two Wilson time moments

For the same stationary test, the first two dissipations bound every
later lag through a rational inequality on the positive transfer
spectrum. The deficit from doubling the first step is exactly the
second moment of the transfer defect. This makes the loss in propagating
the winding block-variance floor an explicit, separately testable term.
-/

set_option autoImplicit false

namespace MathIR.YM.SU2WilsonWindingTwoMomentLag

open MeasureTheory
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.CanonicalTwoTimeWindow
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.SU2WilsonNestedBlockingInstantiation (doobDissip)
open MathIR.YM.SU2MultiscaleEigenDyadicCompression (doobDissip_even_eq_sub_l2NormSq)
open MathIR.YM.SU2WilsonProjectedPivotVariance (projectedPivotRadius projectedPivotRadius_pos)
open MathIR.YM.SU2WilsonWindingBlockVariance (transferDirichlet_meanWinding_ge_projectedBlock)
open MathIR.YM.SU2WilsonWindingCentreCrossing (meanWindingObs)
open MathIR.YM.WilsonTimeMomentCertificate (doobDissip_eq_canonical_spectral_moment)

noncomputable section

variable {L : ℕ} [NeZero L] {β : ℝ}
local notation "S" => spatialTorus3D L
local notation "Obs" => BoundedMeasurableObs (SpatialConfig S)

private theorem bernoulli_transfer_defect {x : ℝ} (hx0 : 0 ≤ x)
    (n : ℕ) :
    (1 + (n : ℝ) * (1 - x)) * x ^ n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h := mul_le_mul_of_nonneg_right
        (show (1 + ((n + 1 : ℕ) : ℝ) * (1 - x)) * x ≤ 1 + (n : ℝ) * (1 - x) by
          rw [Nat.cast_succ]
          nlinarith only [mul_nonneg (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
            (sq_nonneg (1 - x))])
        (pow_nonneg hx0 n)
      rw [pow_succ]
      calc
        _ = ((1 + ((n + 1 : ℕ) : ℝ) * (1 - x)) * x) * x ^ n := by ring
        _ ≤ _ := h.trans ih

private theorem transfer_defect_chord {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (n : ℕ) (t : ℝ) :
    ((n + 1 : ℕ) : ℝ) * (2 * t * (1 - x) -
      t^2 * ((1 - x) + (n : ℝ) * (1 - x)^2)) ≤ 1 - x ^ (n + 1) := by
  let u := 1 - x
  let d := 1 + (n : ℝ) * u
  have hu : 0 ≤ u := sub_nonneg.mpr hx1
  have hd : 0 < d := by dsimp [d]; positivity
  have hPower := mul_le_mul_of_nonneg_right (bernoulli_transfer_defect hx0 n) hx0
  have hLower : ((n + 1 : ℕ) : ℝ) * (u / d) ≤ 1 - x ^ (n + 1) := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hd).mpr
    change (↑(n + 1) : ℝ) * (1 - x) ≤ (1 - x ^ (n + 1)) * (1 + (n : ℝ) * (1 - x))
    rw [pow_succ, Nat.cast_succ]
    nlinarith only [hPower]
  have hMinor : 2 * t * u - t^2 * (u + (n : ℝ) * u^2) ≤ u / d := by
    apply (le_div_iff₀ hd).mpr
    have h := mul_nonneg hu (sq_nonneg (1 - t * d))
    change (2 * t * u - t^2 * (u + (n : ℝ) * u^2)) * d ≤ u
    dsimp only [d] at h ⊢
    nlinarith only [h]
  exact (mul_le_mul_of_nonneg_left hMinor (Nat.cast_nonneg (n + 1))).trans hLower

/-- The second moment of the one-step transfer defect is read from the
first two dissipations of the same stationary Wilson test. -/
theorem doobDefectSecondMoment_eq (E : PrincipalEigenpair S β) (hβ : 0 ≤ β) (f : Obs) :
    (∫ x in Set.Icc (0 : ℝ) 1, (1 - x)^2 ∂canonSpec hβ E (E.ψ0 * f)) =
      2 * doobDissip E 1 f - doobDissip E 2 f := by
  let ν := (canonSpec hβ E (E.ψ0 * f)).restrict (Set.Icc (0 : ℝ) 1)
  have hI (k : ℕ) : Integrable (fun x : ℝ => 1 - x^k) ν :=
    (integrable_const 1).sub ((continuous_pow k).continuousOn.integrableOn_compact isCompact_Icc)
  rw [doobDissip_eq_canonical_spectral_moment hβ E f 1,
    doobDissip_eq_canonical_spectral_moment hβ E f 2]
  change (∫ x : ℝ, (1 - x)^2 ∂ν) = 2 * (∫ x : ℝ, 1 - x^1 ∂ν) - ∫ x : ℝ, 1 - x^2 ∂ν
  rw [← integral_const_mul, ← integral_sub ((hI 1).const_mul 2) (hI 2)]
  apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  ring

/-- The same second moment is the squared norm of the stationary
conditional drift. The identity uses the actual reversible Wilson transfer. -/
theorem doobDissip_firstTwo_eq_driftNormSq (E : PrincipalEigenpair S β) (f : Obs) :
    2 * doobDissip E 1 f - doobDissip E 2 f =
      l2NormSq (groundStateMeasure E) (f - doobMarkovOp E f) := by
  let π := groundStateMeasure E
  let g := doobMarkovOp E f
  have hOne : doobDissip E 1 f = l2NormSq π f - l2Inner π f g := by
    rw [doobDissip, Function.iterate_one, l2Inner_sub_right, l2Inner_self_eq_l2NormSq]
  have hTwo : doobDissip E 2 f = l2NormSq π f - l2NormSq π g := by
    simpa only [Function.iterate_one] using doobDissip_even_eq_sub_l2NormSq E 1 f
  rw [hOne, hTwo]
  change _ = l2NormSq π (f - g)
  rw [← l2Inner_self_eq_l2NormSq π (f - g), l2Inner_sub_left, l2Inner_sub_right,
    l2Inner_sub_right, l2Inner_comm π g f, l2Inner_self_eq_l2NormSq,
    l2Inner_self_eq_l2NormSq]
  ring

/-- Two Wilson transfer moments certify a later dissipation without a
spectral support premise. The division-free form includes the zero test. -/
theorem doobDissip_twoMoment_lower (E : PrincipalEigenpair S β) (hβ : 0 ≤ β) (f : Obs)
    (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * (doobDissip E 1 f)^2 ≤
      (doobDissip E 1 f + (n : ℝ) * (2 * doobDissip E 1 f - doobDissip E 2 f)) *
        doobDissip E (n + 1) f := by
  let ν := (canonSpec hβ E (E.ψ0 * f)).restrict (Set.Icc (0 : ℝ) 1)
  let A := doobDissip E 1 f
  let B := 2 * A - doobDissip E 2 f
  let H := A + (n : ℝ) * B
  let K := ((n + 1 : ℕ) : ℝ)
  let u : ℝ → ℝ := fun x => 1 - x
  have ha : ∫ x, u x ∂ν = A := by
    dsimp only [A]
    rw [doobDissip_eq_canonical_spectral_moment hβ E f 1]
    simp only [pow_one]
    rfl
  have hb : ∫ x, (u x)^2 ∂ν = B := doobDefectSecondMoment_eq E hβ f
  have hA : 0 ≤ A := by
    rw [← ha]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := canonSpec hβ E (E.ψ0 * f)) measurableSet_Icc]
      with x hx
    exact sub_nonneg.mpr hx.2
  have hB : 0 ≤ B := by rw [← hb]; exact integral_nonneg (fun _ => sq_nonneg _)
  have hH : 0 ≤ H := add_nonneg hA (mul_nonneg (Nat.cast_nonneg n) hB)
  by_cases hz : H = 0
  · have hAz : A = 0 := le_antisymm (show A ≤ 0 by
      have h := mul_nonneg (Nat.cast_nonneg n) hB
      dsimp only [H] at hz
      linarith only [hz, h]) hA
    change K * A^2 ≤ H * doobDissip E (n + 1) f
    simp [hAz, hz]
  have hHp : 0 < H := lt_of_le_of_ne hH (Ne.symm hz)
  let t := A / H
  have hu : Integrable u ν := (continuous_const.sub continuous_id).continuousOn.integrableOn_compact isCompact_Icc
  have hu2 : Integrable (fun x => (u x)^2) ν :=
    ((continuous_const.sub continuous_id).pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hw : Integrable (fun x => u x + (n : ℝ) * (u x)^2) ν :=
    hu.add (hu2.const_mul _)
  have hI : Integrable (fun x => 1 - x ^ (n + 1)) ν :=
    (integrable_const 1).sub ((continuous_pow (n + 1)).continuousOn.integrableOn_compact isCompact_Icc)
  have hL : Integrable (fun x => K * (2 * t * u x - t^2 * (u x + (n : ℝ) * (u x)^2))) ν :=
    ((hu.const_mul (2 * t)).sub (hw.const_mul (t^2))).const_mul K
  have hp : ∀ᵐ x ∂ν,
      K * (2 * t * u x - t^2 * (u x + (n : ℝ) * (u x)^2)) ≤ 1 - x ^ (n + 1) := by
    filter_upwards [ae_restrict_mem (μ := canonSpec hβ E (E.ψ0 * f)) measurableSet_Icc]
      with x hx
    exact transfer_defect_chord hx.1 hx.2 n t
  have h := integral_mono_ae hL hI hp
  rw [integral_const_mul, integral_sub (hu.const_mul (2 * t)) (hw.const_mul (t^2)),
    integral_const_mul, integral_const_mul, integral_add hu (hu2.const_mul (n : ℝ)),
    integral_const_mul, ha, hb] at h
  have hAlg : 2 * t * A - t^2 * H = A^2 / H := by dsimp only [t]; field_simp; ring
  change K * (2 * t * A - t^2 * H) ≤ _ at h
  rw [hAlg, ← mul_div_assoc, ← doobDissip_eq_canonical_spectral_moment hβ E f (n + 1)] at h
  exact (div_le_iff₀ hHp).mp h |>.trans_eq (mul_comm _ _)

private theorem pow_succ_ge_tangent {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (j : ℕ) :
    r^(j + 1) + ((j + 1 : ℕ) : ℝ) * r^j * (x - r) ≤ x^(j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
      have h := mul_le_mul_of_nonneg_right ih hx
      have hp := mul_nonneg (show 0 ≤ ((j + 1 : ℕ) : ℝ) * r^j by positivity)
        (sq_nonneg (x - r))
      rw [pow_succ x]
      calc
        _ ≤ (r^(j + 1) + ((j + 1 : ℕ) : ℝ) * r^j * (x-r)) * x := by
          rw [pow_succ r (j + 1), pow_succ r j, Nat.cast_succ,
            show ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 by norm_num]
          rw [Nat.cast_succ] at hp
          nlinarith only [hp]
        _ ≤ _ := h

/-- The first two native dissipations give a geometric lower bound on every
single-lag increment. The coefficient is the mean transfer value under
the spectrum weighted by its one-step defect. -/
theorem doobDissip_increment_ge_geometric (E : PrincipalEigenpair S β) (hβ : 0 ≤ β)
    (f : Obs) (hA : 0 < doobDissip E 1 f) (j : ℕ) :
    let A := doobDissip E 1 f
    let r := (doobDissip E 2 f - A) / A
    A * r^j ≤ doobDissip E (j + 1) f - doobDissip E j f := by
  intro A r
  let ν := (canonSpec hβ E (E.ψ0 * f)).restrict (Set.Icc (0 : ℝ) 1)
  let u : ℝ → ℝ := fun x => 1 - x
  have hu : Integrable u ν :=
    (continuous_const.sub continuous_id).continuousOn.integrableOn_compact isCompact_Icc
  have huX (k : ℕ) : Integrable (fun x => u x * x^k) ν :=
    ((continuous_const.sub continuous_id).mul (continuous_pow k)).continuousOn.integrableOn_compact
      isCompact_Icc
  have hI (k : ℕ) : Integrable (fun x : ℝ => 1 - x^k) ν :=
    (integrable_const 1).sub ((continuous_pow k).continuousOn.integrableOn_compact isCompact_Icc)
  have hIncrement (k : ℕ) :
      ∫ x, u x * x^k ∂ν = doobDissip E (k + 1) f - doobDissip E k f := by
    rw [doobDissip_eq_canonical_spectral_moment hβ E f (k + 1),
      doobDissip_eq_canonical_spectral_moment hβ E f k, ← integral_sub (hI (k + 1)) (hI k)]
    apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [u]
    rw [pow_succ]
    ring
  have hD0 : doobDissip E 0 f = 0 := by
    rw [doobDissip_eq_canonical_spectral_moment hβ E f 0]
    simp
  have hMean : ∫ x, u x ∂ν = A := by
    have h := hIncrement 0
    simpa only [pow_zero, mul_one, hD0, sub_zero] using h
  have hFirst : ∫ x, u x * x ∂ν = r * A := by
    have h := hIncrement 1
    simp only [pow_one] at h
    rw [h]
    dsimp only [r]
    rw [div_mul_cancel₀ _ hA.ne']
  have hr : 0 ≤ r := by
    refine div_nonneg ?_ hA.le
    change 0 ≤ doobDissip E 2 f - doobDissip E 1 f
    rw [← hIncrement 1]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := canonSpec hβ E (E.ψ0 * f)) measurableSet_Icc]
      with x hx
    exact mul_nonneg (sub_nonneg.mpr hx.2) (pow_nonneg hx.1 _)
  cases j with
  | zero => simp [A, hD0]
  | succ j =>
      let c := ((j + 1 : ℕ) : ℝ) * r^j
      have hLin : Integrable (fun x => (r^(j + 1) - c*r) * u x + c * (u x * x)) ν :=
        (hu.const_mul _).add ((by simpa only [pow_one] using huX 1 : Integrable
          (fun x => u x * x) ν).const_mul _)
      have hPoint : ∀ᵐ x ∂ν,
          (r^(j + 1) - c*r) * u x + c * (u x * x) ≤ u x * x^(j + 1) := by
        filter_upwards [ae_restrict_mem (μ := canonSpec hβ E (E.ψ0 * f)) measurableSet_Icc]
          with x hx
        have h := mul_le_mul_of_nonneg_left (pow_succ_ge_tangent hx.1 hr j)
          (show 0 ≤ u x from sub_nonneg.mpr hx.2)
        dsimp only [c] at h ⊢
        linarith only [h]
      have h := integral_mono_ae hLin (huX (j + 1)) hPoint
      rw [integral_add (hu.const_mul _) ((by simpa only [pow_one] using huX 1 : Integrable
        (fun x => u x * x) ν).const_mul _),
        integral_const_mul, integral_const_mul, hMean, hFirst, hIncrement] at h
      calc
        _ = (r^(j + 1) - c*r) * A + c*(r*A) := by ring
        _ ≤ _ := h

/-- Summing the native increment certificate gives a geometric lower
bound from two moments. A single non-vacuum transfer value attains the
scalar bound even if there is also an atom at one. -/
theorem doobDissip_ge_geometric_of_firstTwo (E : PrincipalEigenpair S β) (hβ : 0 ≤ β)
    (f : Obs) (hA : 0 < doobDissip E 1 f) (k : ℕ) :
    let A := doobDissip E 1 f
    let r := (doobDissip E 2 f - A) / A
    A * (∑ j ∈ Finset.range k, r^j) ≤ doobDissip E k f := by
  intro A r
  induction k with
  | zero =>
      rw [doobDissip_eq_canonical_spectral_moment hβ E f 0]
      simp
  | succ k ih =>
      have h := doobDissip_increment_ge_geometric E hβ f hA k
      change A * r^k ≤ doobDissip E (k + 1) f - doobDissip E k f at h
      rw [Finset.sum_range_succ, mul_add]
      linarith only [ih, h]

/-- The winding block floor is a lower bound for the first moment of the
normalized stationary Wilson transfer itself. -/
theorem doobDissip_meanWinding_one_ge_block (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (hL : 2 ≤ L) (d : Fin 3) :
    projectedPivotRadius β ^ 2 / (4 * (L : ℝ)^2) ≤ doobDissip E 1 (meanWindingObs d) := by
  have h := transferDirichlet_meanWinding_ge_projectedBlock hβ hL E d
  rw [doobUnitary_intertwines, doobUnitary_inner, doobUnitary_inner] at h
  rwa [doobDissip, Function.iterate_one, l2Inner_sub_right]

/-- The established block floor accumulates over multiple Wilson steps
when the measured second defect moment is small relative to the first. -/
theorem doobDissip_meanWinding_ge_block_of_relativeSecondMoment (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (hL : 2 ≤ L) (d : Fin 3) (n : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hSecond : 2 * doobDissip E 1 (meanWindingObs d) - doobDissip E 2 (meanWindingObs d) ≤
      p * doobDissip E 1 (meanWindingObs d)) :
    ((n + 1 : ℕ) : ℝ) * (projectedPivotRadius β ^ 2 / (4 * (L : ℝ)^2)) /
        (1 + (n : ℝ) * p) ≤ doobDissip E (n + 1) (meanWindingObs d) := by
  let f : Obs := meanWindingObs d
  let A := doobDissip E 1 f
  let B := 2 * A - doobDissip E 2 f
  let D := doobDissip E (n + 1) f
  let F := projectedPivotRadius β ^ 2 / (4 * (L : ℝ)^2)
  let K := ((n + 1 : ℕ) : ℝ)
  have hf := doobDissip_meanWinding_one_ge_block E hβ hL d
  have hF : 0 < F := by
    have := projectedPivotRadius_pos hβ
    dsimp only [F]
    positivity
  have hA : 0 < A := hF.trans_le hf
  have hD : 0 ≤ D := MathIR.YM.SU2WilsonNestedBlockingInstantiation.doobDissip_nonneg E (n + 1) f
  have hProd : A + (n : ℝ) * B ≤ (1 + (n : ℝ) * p) * A := by
    have h := mul_le_mul_of_nonneg_left hSecond (Nat.cast_nonneg n)
    change (n : ℝ) * B ≤ (n : ℝ) * (p * A) at h
    linarith only [h]
  have h := (doobDissip_twoMoment_lower E hβ f n).trans (mul_le_mul_of_nonneg_right hProd hD)
  change K * A^2 ≤ (1 + (n : ℝ) * p) * A * D at h
  have hCancel : K * A ≤ D * (1 + (n : ℝ) * p) := by
    apply (mul_le_mul_iff_right₀ hA).mp
    calc
      _ = K * A^2 := by ring
      _ ≤ (1 + (n : ℝ) * p) * A * D := h
      _ = _ := by ring
  apply (div_le_iff₀ (by positivity : 0 < 1 + (n : ℝ) * p)).mpr
  exact (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _)).trans hCancel

/-- At the actual rounded physical lag, a relative drift budget of order
the lattice spacing propagates the block floor with the explicit time
factor. The bound is on the same stationary mean winding observable. -/
theorem doobDissip_meanWinding_ge_block_at_physicalLag (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (hL : 2 ≤ L) (d : Fin 3)
    {a τ C : ℝ} (ha : 0 < a) (hτ : 0 < τ) (hC : 0 ≤ C)
    (hDrift : l2NormSq (groundStateMeasure E)
        (meanWindingObs d - doobMarkovOp E (meanWindingObs d)) ≤
      (C * a) * doobDissip E 1 (meanWindingObs d)) :
    ((τ / a) * (projectedPivotRadius β ^ 2 / (4 * (L : ℝ)^2))) / (1 + C * τ) ≤
      doobDissip E ⌈τ / a⌉₊ (meanWindingObs d) := by
  have hx : 0 < τ / a := div_pos hτ ha
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr hx).ne'
  have hLow : τ / a ≤ ((n + 1 : ℕ) : ℝ) := by
    simpa only [hn, Nat.succ_eq_add_one] using Nat.le_ceil (τ / a)
  have hHigh : (n : ℝ) ≤ τ / a := by
    have hk := Nat.ceil_lt_add_one hx.le
    rw [hn, Nat.cast_succ] at hk
    linarith only [hk]
  have hTime : (n : ℝ) * a ≤ τ := (le_div_iff₀ ha).mp hHigh
  have hDen : 1 + (n : ℝ) * (C * a) ≤ 1 + C * τ := by
    have hMul := mul_le_mul_of_nonneg_left hTime hC
    linarith only [hMul]
  have hSecond := hDrift
  rw [← doobDissip_firstTwo_eq_driftNormSq] at hSecond
  have h := doobDissip_meanWinding_ge_block_of_relativeSecondMoment E hβ hL d n
    (mul_nonneg hC ha.le) hSecond
  rw [hn, Nat.succ_eq_add_one]
  calc
    _ ≤ (((n + 1 : ℕ) : ℝ) * (projectedPivotRadius β ^ 2 / (4 * (L : ℝ)^2))) /
        (1 + C * τ) := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hLow (by positivity)) (by positivity)
    _ ≤ _ := (div_le_div_of_nonneg_left (by positivity) (by positivity) hDen).trans h

/-- A relative drift budget lower-bounds every lag on the same observable,
with the actual first dissipation as the numerator. -/
theorem doobDissip_ge_geometric_of_relativeDrift (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (f : Obs) (hA : 0 < doobDissip E 1 f) (k : ℕ) {p : ℝ} (hp : p ≤ 1)
    (hDrift : l2NormSq (groundStateMeasure E) (f - doobMarkovOp E f) ≤ p * doobDissip E 1 f) :
    doobDissip E 1 f * (∑ j ∈ Finset.range k, (1-p)^j) ≤ doobDissip E k f := by
  let A := doobDissip E 1 f
  let r := (doobDissip E 2 f - A) / A
  rw [← doobDissip_firstTwo_eq_driftNormSq] at hDrift
  have hr : 1 - p ≤ r := by
    apply (le_div_iff₀ hA).mpr
    change (1 - p) * A ≤ doobDissip E 2 f - A
    change 2 * A - doobDissip E 2 f ≤ p * A at hDrift
    linarith only [hDrift]
  have hSum := Finset.sum_le_sum (s := Finset.range k)
    (fun j _ => pow_le_pow_left₀ (sub_nonneg.mpr hp) hr j)
  exact (mul_le_mul_of_nonneg_left hSum hA.le).trans
    (doobDissip_ge_geometric_of_firstTwo E hβ f hA k)

/-- The first-moment block floor also feeds the sharper geometric bound
when the relative drift budget is at most one. -/
theorem doobDissip_meanWinding_ge_block_geometric (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (hL : 2 ≤ L) (d : Fin 3) (k : ℕ) {p : ℝ} (hp : p ≤ 1)
    (hDrift : l2NormSq (groundStateMeasure E)
        (meanWindingObs d - doobMarkovOp E (meanWindingObs d)) ≤
      p * doobDissip E 1 (meanWindingObs d)) :
    (projectedPivotRadius β ^ 2 / (4 * (L : ℝ)^2)) *
      (∑ j ∈ Finset.range k, (1-p)^j) ≤ doobDissip E k (meanWindingObs d) := by
  have hFloor := doobDissip_meanWinding_one_ge_block E hβ hL d
  have hF : 0 < projectedPivotRadius β ^ 2 / (4 * (L : ℝ)^2) := by
    have := projectedPivotRadius_pos hβ
    positivity
  have hSum := Finset.sum_nonneg (s := Finset.range k)
    (fun j _ => pow_nonneg (sub_nonneg.mpr hp) j)
  exact (mul_le_mul_of_nonneg_right hFloor hSum).trans
    (doobDissip_ge_geometric_of_relativeDrift E hβ _ (hF.trans_le hFloor) k hp hDrift)

#print axioms doobDefectSecondMoment_eq
#print axioms doobDissip_firstTwo_eq_driftNormSq
#print axioms doobDissip_twoMoment_lower
#print axioms doobDissip_increment_ge_geometric
#print axioms doobDissip_ge_geometric_of_firstTwo
#print axioms doobDissip_meanWinding_one_ge_block
#print axioms doobDissip_meanWinding_ge_block_of_relativeSecondMoment
#print axioms doobDissip_meanWinding_ge_block_at_physicalLag
#print axioms doobDissip_ge_geometric_of_relativeDrift
#print axioms doobDissip_meanWinding_ge_block_geometric

end
end MathIR.YM.SU2WilsonWindingTwoMomentLag
