/-
Native adaptation of 0x90, Forgejo repository 0x90/yangs-mills-proof,
PR 5 revision 63966fa9336b095c3d8c26c4b73016256b80102d (Apache-2.0).
Sources: continuum-gap/lean/DiscreteBrascampLiebTransfer.lean §2,
continuum-gap/audits/w24a-discrete-brascamp-lieb-transfer-lean.md, and
continuum-gap/audits/w25a-blind-referee.md.
-/
import MathIR.YM.SU2MultiscaleEigenDyadicCompressionBridge

/-! # Even-power coercivity of the periodic SU(2) Wilson Doob operator

All forms use the ground-state probability of the same principal eigenpair.
The square-norm bound on the specified invariant class is an input.
-/

set_option autoImplicit false

namespace MathIR.YM.SU2DoobEvenPowerCoercivity

open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2WilsonNestedBlockingInstantiation
open MathIR.YM.SU2MultiscaleEigenDyadicCompression

variable {L : ℕ} [NeZero L] {β : ℝ}
local notation "Slice" => spatialTorus3D L
local notation "Obs" => BoundedMeasurableObs (SpatialConfig Slice)

theorem iterate_l2NormSq_le_of_invariant (E : PrincipalEigenpair Slice β)
    (Inv : Obs → Prop) (hInv : ∀ f, Inv f → Inv (doobMarkovOp E f))
    {q : ℝ} (hq : 0 ≤ q)
    (hstep : ∀ f, Inv f → l2NormSq (groundStateMeasure E) (doobMarkovOp E f) ≤
      q * l2NormSq (groundStateMeasure E) f)
    (k : ℕ) (f : Obs) (hf : Inv f) :
    l2NormSq (groundStateMeasure E) ((doobMarkovOp E)^[k] f) ≤
      q ^ k * l2NormSq (groundStateMeasure E) f := by
  have hiterate : ∀ n : ℕ, Inv ((doobMarkovOp E)^[n] f) := by
    intro n
    induction n with
    | zero => exact hf
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hInv _ ih
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (hstep _ (hiterate k)).trans (mul_le_mul_of_nonneg_left ih hq)

/-- The exact even-step form turns any half-lag square-norm bound into coercivity. -/
theorem l2NormSq_le_mul_doobDissip_even_of_iterate (E : PrincipalEigenpair Slice β)
    (k : ℕ) (f : Obs) {q : ℝ} (hq : q < 1)
    (hcontr : l2NormSq (groundStateMeasure E) ((doobMarkovOp E)^[k] f) ≤
      q * l2NormSq (groundStateMeasure E) f) :
    l2NormSq (groundStateMeasure E) f ≤ (1 / (1 - q)) * doobDissip E (2 * k) f := by
  rw [doobDissip_even_eq_sub_l2NormSq, one_div_mul_eq_div,
    le_div_iff₀ (sub_pos.mpr hq), mul_sub, mul_one, mul_comm _ q]
  exact sub_le_sub_left hcontr _

/-- A one-step squared ratio `r / (1 + r)` on an invariant class gives the same
coercivity constant `1 + r` at every positive even lag. -/
theorem even_power_dirichlet_coercivity (E : PrincipalEigenpair Slice β)
    (Inv : Obs → Prop) (hInv : ∀ f, Inv f → Inv (doobMarkovOp E f))
    {r : ℝ} (hr : 0 ≤ r)
    (hstep : ∀ f, Inv f → l2NormSq (groundStateMeasure E) (doobMarkovOp E f) ≤
      (r / (1 + r)) * l2NormSq (groundStateMeasure E) f)
    {k : ℕ} (hk : 1 ≤ k) (f : Obs) (hf : Inv f) :
    l2NormSq (groundStateMeasure E) f ≤ (1 + r) * doobDissip E (2 * k) f := by
  have hd : 0 < 1 + r := by linarith
  have hq0 : 0 ≤ r / (1 + r) := div_nonneg hr hd.le
  have hq1 : r / (1 + r) < 1 := (div_lt_one hd).2 (by linarith)
  have hpow : (r / (1 + r)) ^ k ≤ r / (1 + r) := by
    simpa only [pow_one] using pow_le_pow_of_le_one hq0 hq1.le hk
  have hcontr := (iterate_l2NormSq_le_of_invariant E Inv hInv hq0 hstep k f hf).trans
    (mul_le_mul_of_nonneg_right hpow (l2NormSq_nonneg (groundStateMeasure E) f))
  have hinv : 1 / (1 - r / (1 + r)) = 1 + r := by
    have heq : 1 - r / (1 + r) = 1 / (1 + r) := by
      field_simp [hd.ne']
      ring
    rw [heq, one_div_one_div]
  simpa only [hinv] using l2NormSq_le_mul_doobDissip_even_of_iterate E k f hq1 hcontr

/-- Specialization to the orthogonal complement of the constant observable. -/
theorem even_power_dirichlet_coercivity_centered (E : PrincipalEigenpair Slice β)
    {r : ℝ} (hr : 0 ≤ r)
    (hstep : ∀ f : Obs, l2Inner (groundStateMeasure E) f 1 = 0 →
      l2NormSq (groundStateMeasure E) (doobMarkovOp E f) ≤
        (r / (1 + r)) * l2NormSq (groundStateMeasure E) f)
    {k : ℕ} (hk : 1 ≤ k) (f : Obs) (hf : l2Inner (groundStateMeasure E) f 1 = 0) :
    l2NormSq (groundStateMeasure E) f ≤ (1 + r) * doobDissip E (2 * k) f :=
  even_power_dirichlet_coercivity E (fun g => l2Inner (groundStateMeasure E) g 1 = 0)
    (fun g hg => by rw [← doobMarkovOp_selfAdjoint, doobMarkovOp_one, hg]) hr hstep hk f hf

/-- The projected generator `r⁻¹ Q` has the explicit resolvent below and its
resolvent form is bounded by the Wilson even-step dissipation. `Q` is a
self-adjoint idempotent for the ground-state pairing and commutes with the
same Doob operator. -/
theorem resolvent_generator_bridge_sharp (E : PrincipalEigenpair Slice β)
    (Q : Obs →ₗ[ℝ] Obs) (hQ : ∀ f, Q (Q f) = Q f)
    (hQsymm : ∀ f g, l2Inner (groundStateMeasure E) (Q f) g =
      l2Inner (groundStateMeasure E) f (Q g))
    (hcomm : ∀ f, doobMarkovOp E (Q f) = Q (doobMarkovOp E f))
    {r : ℝ} (hr : 0 < r)
    (hstep : ∀ f, Q f = f → l2NormSq (groundStateMeasure E) (doobMarkovOp E f) ≤
      (r / (1 + r)) * l2NormSq (groundStateMeasure E) f)
    {k : ℕ} (hk : 1 ≤ k) (f : Obs) :
    let α : ℝ := 1 / r
    let y : Obs := f - (1 / (1 + r)) • Q f
    (1 + 1 / α = 1 + r) ∧
      (∀ g, l2Inner (groundStateMeasure E) g (α • Q g) =
        α * l2NormSq (groundStateMeasure E) (Q g)) ∧
      y + α • Q y = f ∧
      l2Inner (groundStateMeasure E) f (f - y) ≤ doobDissip E (2 * k) f := by
  intro α y
  let π := groundStateMeasure E
  have hd : 0 < 1 + r := by linarith
  have hform (g : Obs) : l2Inner π g (Q g) = l2NormSq π (Q g) := by
    rw [← l2Inner_self_eq_l2NormSq, hQsymm, hQ]
  refine ⟨by simp [α], fun g => by rw [l2Inner_smul_right, hform], ?_, ?_⟩
  · dsimp [y, α]
    have hs : Q f - (1 / (1 + r)) • Q f = (1 - 1 / (1 + r)) • Q f := by
      rw [sub_smul, one_smul]
    rw [map_sub, map_smul, hQ, hs, smul_smul]
    have hc : (1 / r) * (1 - 1 / (1 + r)) = 1 / (1 + r) := by
      field_simp [hr.ne', hd.ne']
      ring
    rw [hc, sub_add_cancel]
  · let P := doobMarkovOp E
    have hcomm_pow (n : ℕ) (g : Obs) : Q (P^[n] g) = P^[n] (Q g) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          ← hcomm, ih]
    have hsubtract (g : Obs) : Q (g - P^[2 * k] g) = Q g - P^[2 * k] (Q g) := by
      rw [map_sub, hcomm_pow]
    have hsplit : doobDissip E (2 * k) f =
        doobDissip E (2 * k) (Q f) + doobDissip E (2 * k) (f - Q f) := by
      have hdiff : f - Q f - P^[2 * k] (f - Q f) =
          (f - P^[2 * k] f) - (Q f - P^[2 * k] (Q f)) := by
        rw [show P^[2 * k] (f - Q f) = P^[2 * k] f - P^[2 * k] (Q f) from
          doobMarkovOp_iterate_sub E _ _ _]
        abel
      change l2Inner π f (f - P^[2 * k] f) =
        l2Inner π (Q f) (Q f - P^[2 * k] (Q f)) +
          l2Inner π (f - Q f) (f - Q f - P^[2 * k] (f - Q f))
      rw [hdiff, ← hsubtract f]
      generalize f - P^[2 * k] f = z
      simp only [l2Inner_sub_left, l2Inner_sub_right]
      rw [hQsymm f (Q z), hQ, hQsymm f z]
      ring
    have hcoerc := even_power_dirichlet_coercivity E (fun g => Q g = g)
      (fun g hg => by rw [← hcomm, hg]) hr.le hstep hk (Q f) (hQ f)
    have hxy : f - y = (1 / (1 + r)) • Q f := by dsimp [y]; abel
    rw [hxy, l2Inner_smul_right, hform, hsplit, one_div_mul_eq_div]
    exact ((div_le_iff₀ hd).2 (by simpa only [mul_comm] using hcoerc)).trans
      (le_add_of_nonneg_right (doobDissip_nonneg E _ _))

#print axioms iterate_l2NormSq_le_of_invariant
#print axioms l2NormSq_le_mul_doobDissip_even_of_iterate
#print axioms even_power_dirichlet_coercivity
#print axioms even_power_dirichlet_coercivity_centered
#print axioms resolvent_generator_bridge_sharp

end MathIR.YM.SU2DoobEvenPowerCoercivity
