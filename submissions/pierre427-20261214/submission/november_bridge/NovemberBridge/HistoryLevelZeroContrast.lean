import NovemberBridge.WilsonMatchedBoxSeed

/-! # Level-zero contrast of a represented history

`cubeDeficit_add_width_le_root_contrast` bounds the bare cube deficit by the level-zero
contrast

  `K(N,p,q) = 16 log ∫ rep(N,p,0).eval − log ∫ rep(N,q,0).eval`

of a selected history. This module records what the vendor's level-zero data can and cannot
say about `K`.

* `contrast_eq_bare`: by exactness `K` is the bare-coupling partition contrast. No level-zero
  constant enters.
* `contrast_split`: when the level-zero sides double, `K` splits as
  `16 |sites_p| (v_p − v_q)` plus the contrast of the non-extensive residual densities. The
  extensive term cancels exactly when the vacuum constants agree. Nothing in `Selected`,
  `Conv` or `Lawful` makes them agree. `path_shared` shares only the path data.
* `lawful_data_do_not_bound_contrast`: the vacuum constant `v` appears in no `Lawful` or `Conv`
  field. Shifting it keeps every `Lawful` constant, the budget point, the clip and the coupling,
  and moves `K` to any prescribed real. So no bound on `K` follows from the `Lawful`
  constants (`δ`, `w`, the budget) alone.
* `box_gap_of_contrast_le`: conversely, `K ≤ 1/200` with ordered couplings forces every excited
  transfer energy on the side-`L` spatial torus, at every coupling between the two bare
  couplings, to satisfy `L · E ≥ log 2`. So the seed is gap-strength input on a box whose
  level-zero coupling is `bar`.
-/

set_option autoImplicit false
noncomputable section

namespace NovemberBridge.HistoryLevelZeroContrast

open MeasureTheory YM.RG YM.Lattice
open MathIR.YM.SU2WilsonBoxPurity
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PhysicalTransferEigenbasis
open NovemberBridge.WilsonMatchedBoxSeed (cubeDeficit_add_width_le_root_contrast)

variable {G : YM.Gauge} {n : YM.Lattice.Side}

/-! ### The vacuum constant -/

/-- The same representation with its vacuum constant shifted by `t`. -/
def shiftVac (R : Rep G n) (t : ℝ) : Rep G n := { R with v := R.v + t }

/-- `Lawful` never reads the vacuum constant. -/
theorem shiftVac_lawful {R : Rep G n} {σ C Λ δ w : ℝ} (h : R.Lawful σ C Λ δ w) (t : ℝ) :
    (shiftVac R t).Lawful σ C Λ δ w :=
  ⟨h.paths, h.labels⟩

theorem shiftVac_eval (R : Rep G n) (t : ℝ) (U : YM.Wilson.Config G n) :
    (shiftVac R t).eval U = Real.exp (t * Fintype.card (Site n)) * R.eval U := by
  simp only [Rep.eval, Rep.exponent, shiftVac]
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem integral_shiftVac_eval (R : Rep G n) (t : ℝ) (μ : Measure (YM.Wilson.Config G n)) :
    ∫ U, (shiftVac R t).eval U ∂μ = Real.exp (t * Fintype.card (Site n)) * ∫ U, R.eval U ∂μ := by
  simp_rw [shiftVac_eval]
  exact integral_const_mul _ _

/-- The density with the extensive vacuum factor removed. -/
def residual (R : Rep G n) (U : YM.Wilson.Config G n) : ℝ :=
  Real.exp (-R.path.inChannels R.clip R.p R.beta U - R.activities.additive R.p U) *
    R.activities.gas R.p U

theorem eval_eq_residual (R : Rep G n) (U : YM.Wilson.Config G n) :
    R.eval U = Real.exp (R.v * Fintype.card (Site n)) * residual R U := by
  simp only [Rep.eval, Rep.exponent, residual]
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem log_integral_eval (R : Rep G n) (μ : Measure (YM.Wilson.Config G n))
    (hpos : 0 < ∫ U, R.eval U ∂μ) :
    Real.log (∫ U, R.eval U ∂μ) =
      R.v * Fintype.card (Site n) + Real.log (∫ U, residual R U ∂μ) := by
  have he : ∫ U, R.eval U ∂μ = Real.exp (R.v * Fintype.card (Site n)) * ∫ U, residual R U ∂μ := by
    simp_rw [eval_eq_residual R]
    exact integral_const_mul _ _
  have hres : (∫ U, residual R U ∂μ) ≠ 0 := by
    intro h0
    rw [he, h0, mul_zero] at hpos
    exact lt_irrefl _ hpos
  rw [he, Real.log_mul (Real.exp_pos _).ne' hres, Real.log_exp]

/-! ### The level-zero contrast of a history -/

/-- `16 log ∫ rep(N,p,0) − log ∫ rep(N,q,0)` against probability Haar. -/
def contrast (A : History G) (N p q : ℕ) : ℝ :=
  16 * Real.log (∫ U, (A.rep N p 0).eval U ∂YM.Wilson.prior G _) -
    Real.log (∫ U, (A.rep N q 0).eval U ∂YM.Wilson.prior G _)

theorem integral_level_zero_pos (A : History G) (h : A.Selected) (N p : ℕ) :
    0 < ∫ U, (A.rep N p 0).eval U ∂YM.Wilson.prior G _ := by
  rw [A.partition_eq h N p 0 (Nat.zero_le _)]
  exact YM.Wilson.partition_pos _

/-- By exactness, the level-zero contrast is the partition contrast at the two bare couplings. -/
theorem contrast_eq_bare (A : History G) (h : A.Selected) (N p q : ℕ) :
    contrast A N p q =
      16 * Real.log (YM.Wilson.partition G (A.S.side N p) (A.β N p N)) -
        Real.log (YM.Wilson.partition G (A.S.side N q) (A.β N q N)) := by
  rw [contrast, A.partition_eq h N p 0 (Nat.zero_le _), A.partition_eq h N q 0 (Nat.zero_le _)]

/-- Extensive cancellation with an explicit remainder: when the level-zero sides double, the
contrast is `16 |sites_p| (v_p − v_q)` plus the contrast of the residual densities. -/
theorem contrast_split (A : History G) (h : A.Selected) (N p q : ℕ)
    (hSide : (A.S.side 0 q).val = 2 * (A.S.side 0 p).val) :
    contrast A N p q =
      16 * (Fintype.card (Site (A.S.side 0 p)) : ℝ) * ((A.rep N p 0).v - (A.rep N q 0).v) +
        (16 * Real.log (∫ U, residual (A.rep N p 0) U ∂YM.Wilson.prior G _) -
          Real.log (∫ U, residual (A.rep N q 0) U ∂YM.Wilson.prior G _)) := by
  have hcard : (Fintype.card (Site (A.S.side 0 q)) : ℝ) =
      16 * Fintype.card (Site (A.S.side 0 p)) := by
    rw [site_card, site_card, hSide]
    push_cast
    ring
  rw [contrast, log_integral_eval _ _ (integral_level_zero_pos A h N p),
    log_integral_eval _ _ (integral_level_zero_pos A h N q), hcard]
  ring

/-- The `Lawful` and `Conv` data do not bound the contrast. For any real `K`, replacing the
period-`q` level-zero representation by a vacuum shift keeps its path data, clip, activities,
budget point and coupling. It also keeps `Lawful` with the constants `Conv` prescribes at level
zero, and it makes the contrast equal `K`. The replacement is not part of a selected history:
exactness is what pins `v`. -/
theorem lawful_data_do_not_bound_contrast (A : History G) (h : A.Selected) (N p q : ℕ)
    (K : ℝ) :
    ∃ R : Rep G (A.S.side 0 q),
      R.path = (A.rep N q 0).path ∧ R.clip = (A.rep N q 0).clip ∧
      R.activities = (A.rep N q 0).activities ∧ R.p = (A.rep N q 0).p ∧
      R.beta = (A.rep N q 0).beta ∧
      R.Lawful (A.levels.params 0).width (A.levels.params 0).paths
        (A.levels.clock.loopCap 0) (A.levels.clock.allowance 0)
        (A.levels.clock.forcedAllowance 0) ∧
      16 * Real.log (∫ U, (A.rep N p 0).eval U ∂YM.Wilson.prior G _) -
        Real.log (∫ U, R.eval U ∂YM.Wilson.prior G _) = K := by
  set c : ℝ := (Fintype.card (Site (A.S.side 0 q)) : ℝ) with hc
  have hcpos : 0 < c := by
    rw [hc, site_card]
    exact_mod_cast pow_pos (A.S.side 0 q).pos 4
  set t : ℝ := (contrast A N p q - K) / c with ht
  refine ⟨shiftVac (A.rep N q 0) t, rfl, rfl, rfl, rfl, rfl,
    shiftVac_lawful (h.represents N q 0 (Nat.zero_le _)).good t, ?_⟩
  have hq := integral_level_zero_pos A h N q
  rw [integral_shiftVac_eval, Real.log_mul (Real.exp_pos _).ne' hq.ne', Real.log_exp, ← hc]
  have htc : t * c = contrast A N p q - K := by
    rw [ht]
    field_simp
  rw [htc]
  unfold contrast
  ring

/-! ### What `K ≤ 1/200` would force -/

/-- A level-zero contrast at most `1/200`, with ordered bare couplings, forces every excited
transfer energy on the side-`L` spatial torus, at every coupling between the two bare couplings,
to be at least `log 2 / L` in lattice units. This is a gap on the box the history starts from. -/
theorem box_gap_of_contrast_le (A : History NovSUtwo) (h : A.Selected) (N p q : ℕ)
    (hL : 3 ≤ (A.S.side N p).val)
    (hSides : (A.S.side N q).val = 2 * (A.S.side N p).val)
    (hα : 0 ≤ A.β N p N) (hαγ : A.β N p N ≤ A.β N q N)
    (hK : contrast A N p q ≤ 1/200)
    {β : ℝ} (hαβ : A.β N p N ≤ β) (hβγ : β ≤ A.β N q N)
    [NeZero (A.S.side N p).val]
    (V : PrincipalEigenpair (spatialTorus3D (A.S.side N p).val) β) :
    ∀ k : physPosIdx (spatialTorus3D (A.S.side N p).val) (hα.trans hαβ),
      k ≠ physZeroIdx (spatialTorus3D (A.S.side N p).val) (hα.trans hαβ) V →
        Real.log 2 / (A.S.side N p).val ≤
          physExcitationEnergy (spatialTorus3D (A.S.side N p).val) (hα.trans hαβ) V k := by
  have hroot := cubeDeficit_add_width_le_root_contrast A h N p q hL hSides hα hαβ hβγ
  have hγ : 0 < 4 * A.β N q N + 1 := by linarith
  have hwidth : 0 ≤ (96 * ((A.S.side N p).val : ℝ)^4 / (4 * A.β N q N + 1)) *
      (A.β N q N - A.β N p N) :=
    mul_nonneg (div_nonneg (by positivity) hγ.le) (by linarith)
  have hseed : cubeDeficit (A.S.side N p).val β ≤ 1/200 := by
    have : contrast A N p q = 16 * Real.log (∫ U, (A.rep N p 0).eval U ∂YM.Wilson.prior NovSUtwo _) -
        Real.log (∫ U, (A.rep N q 0).eval U ∂YM.Wilson.prior NovSUtwo _) := rfl
    linarith
  intro k hk
  have hgap := physicalGap_of_cubeDeficit_sharp (L := (A.S.side N p).val)
    (l := (A.S.side N p).val) (by omega) le_rfl (hα.trans hαβ) one_pos hseed V k hk
  simpa only [one_mul, div_one] using hgap

#print axioms shiftVac_lawful
#print axioms shiftVac_eval
#print axioms integral_shiftVac_eval
#print axioms eval_eq_residual
#print axioms log_integral_eval
#print axioms integral_level_zero_pos
#print axioms contrast_eq_bare
#print axioms contrast_split
#print axioms lawful_data_do_not_bound_contrast
#print axioms box_gap_of_contrast_le

end NovemberBridge.HistoryLevelZeroContrast
