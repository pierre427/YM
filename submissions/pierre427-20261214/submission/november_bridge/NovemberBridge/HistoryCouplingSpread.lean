import YM.Price.Waits
import YM.Source.Construction

/-! Period geometry and cross-period spreads of the selected RG history. -/
set_option autoImplicit false
noncomputable section
namespace NovemberBridge.HistoryCouplingSpread

open YM YM.RG Filter
open scoped BigOperators Topology

/-- Period geometry suffices for doubling sides at every depth. -/
theorem side_double_iff (S : Schedule) (N p q : ℕ) :
    (S.side N q).val = 2 * (S.side N p).val ↔
    (S.period q).val = 2 * (S.period p).val := by
  simp only [Schedule.side, PNat.mul_coe, ← Nat.mul_assoc]
  exact Nat.mul_left_inj (Nat.ne_of_gt (S.denominator N).property)

/-- The explicit period constructor used inside the supply proof admits a
partner at a known index even though its initial head is chosen noncomputably. -/
theorem page_partner (M p : ℕ) :
    (Supply.Program.page (M + (M+2*p+1))).val =
      2 * (Supply.Program.page (M+p)).val := by
  change 4*(M+(M+2*p+1)+1) = 2*(4*(M+p+1))
  omega

/-- Exact cancellation of the universal one-loop term and of the common IR
endpoint. This is an identity of the actual selected couplings. -/
theorem signed_spread {G : Gauge} {A : History G} (h : A.Selected)
    (N p q m : ℕ) :
    A.β N p m - A.β N q m = ∑ k ∈ Finset.range m,
      ((A.β N p (k+1) - A.β N p k - G.slopeConstant * Real.log (A.S.block k).val) -
       (A.β N q (k+1) - A.β N q k - G.slopeConstant * Real.log (A.S.block k).val)) := by
  induction m with
  | zero => simp [h.reaches]
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring

/-- The common-endpoint cumulative drift bound is uniform in both periods. -/
theorem spread_le_drift {G : Gauge} {A : History G} (h : A.Selected)
    (N p q m : ℕ) (hm : m ≤ N) :
    |A.β N p m - A.β N q m| ≤ 2 * ∑ k ∈ Finset.range m, (A.levels.params (k+1)).drift := by
  rw [signed_spread h, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k hk
  have hkN := lt_of_lt_of_le (Finset.mem_range.mp hk) hm
  exact (abs_sub _ _).trans (by linarith only [(h.steps N p k hkN).2, (h.steps N q k hkN).2])

/-- Uniform relative control includes period indices that vary with cutoff. -/
theorem spread_running {G : Gauge} {A : History G} (h : A.Selected) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ N p q, m ≤ N →
      |A.β N p m - A.β N q m| ≤ ε * A.S.scale m := by
  filter_upwards [h.running (ε/2) (half_pos he)] with m H
  intro N p q hm
  have hz : A.β N p m - A.β N q m =
      (A.β N p m - A.levels.clock.hatBeta m) - (A.β N q m - A.levels.clock.hatBeta m) := by ring
  rw [hz]
  exact (abs_sub _ _).trans (by linarith only [H N p hm,H N q hm])

/-- Explicit budget once only the stage gates are retained. -/
def gateBudget {G : Gauge} (A : History G) (m : ℕ) : ℝ :=
  2 * ∑ k ∈ Finset.range m, Real.log (A.S.block k).val / (A.levels.clock.J (k+1) : ℝ)^2

theorem spread_le_gate {G : Gauge} {A : History G} (h : A.Selected)
    (N p q m : ℕ) (hm : m ≤ N) :
    |A.β N p m - A.β N q m| ≤ gateBudget A m := by
  apply (spread_le_drift h N p q m hm).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : 0 ≤ (2:ℝ))
  apply Finset.sum_le_sum
  intro k _
  have hlog : 0 < Real.log (A.S.block k).val := Real.log_pos (by
    exact_mod_cast (show 1 < (A.S.block k).val by have := A.S.block_large k; omega))
  have H := (div_le_iff₀ hlog).mp (A.levels.fits.driftSmall k)
  simpa only [div_eq_mul_inv, mul_comm] using H

/-- A stage gate is already a positive constant at step one; later
nonnegative widths cannot turn this *upper envelope* into an inverse-volume
error. This does not lower-bound the actual period-to-period spread. -/
theorem gate_first_le {G : Gauge} (A : History G) {N : ℕ} (hN : 1 ≤ N) :
    0 < gateBudget A 1 ∧ gateBudget A 1 ≤ gateBudget A N := by
  let term := fun k : ℕ => Real.log (A.S.block k).val / (A.levels.clock.J (k+1) : ℝ)^2
  have ht (k) : 0 < term k := by
    have hl : 0 < Real.log (A.S.block k).val := Real.log_pos (by
      exact_mod_cast (show 1 < (A.S.block k).val by have := A.S.block_large k; omega))
    have hJ : 0 < (A.levels.clock.J (k+1) : ℝ) := by
      exact_mod_cast (show 0 < A.levels.clock.J (k+1) by have := A.levels.clock.adm (k+1); omega)
    exact div_pos hl (sq_pos_of_pos hJ)
  change 0 < 2 * ∑ k ∈ Finset.range 1, term k ∧
    2 * ∑ k ∈ Finset.range 1, term k ≤ 2 * ∑ k ∈ Finset.range N, term k
  constructor
  · simpa using mul_pos (by norm_num : (0:ℝ)<2) (ht 0)
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) (fun k _ _ => (ht k).le)

theorem gate_not_inverse_fourth {G : Gauge} (A : History G) (p : ℕ) :
    ¬ Tendsto (fun N => gateBudget A N * ((A.S.side N p).val : ℝ)^4) atTop (nhds 0) := by
  intro H
  obtain ⟨hp,_⟩ := gate_first_le A (N := 1) le_rfl
  obtain ⟨N,hN⟩ := eventually_atTop.mp (H.eventually (gt_mem_nhds hp))
  let n := max N 1
  have Hsmall := hN n (le_max_left ..)
  have Hlarge := (gate_first_le A (N := n) (le_max_right ..)).2
  have hside : 1 ≤ ((A.S.side n p).val : ℝ) := by exact_mod_cast (A.S.side n p).property
  have hpow : 1 ≤ ((A.S.side n p).val : ℝ)^4 := one_le_pow₀ hside
  exact Hsmall.not_ge (Hlarge.trans (le_mul_of_one_le_right (hp.le.trans Hlarge) hpow))

/-- Replacing only period data leaves the scale calendar intact. -/
def withPeriods {G : Gauge} (C : Calendar G) (t : ℕ → Lattice.Side)
    (h4 : ∀ p, 4 ∣ (t p).val) (hinc : StrictMono (fun p => (t p).val)) : Calendar G :=
  { C with schedule := { C.schedule with period := t, period_four := h4, period_strict := hinc } }

theorem fits_withPeriods {G : Gauge} {C : Calendar G} (h : C.Fits) (t : ℕ → Lattice.Side)
    (h4 : ∀ p, 4 ∣ (t p).val) (hinc : StrictMono (fun p => (t p).val))
    (hhead : (C.schedule.period 0).val ≤ (t 0).val) : (withPeriods C t h4 hinc).Fits := by
  let D := withPeriods C t h4 hinc
  have den (m) : D.schedule.denominator m = C.schedule.denominator m := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [Schedule.denominator,ih]; rfl
  have scale (m) : D.schedule.scale m = C.schedule.scale m := by simp only [Schedule.scale,Schedule.a,den]
  have hat (m) : D.hatBeta m = C.hatBeta m := by simp only [Calendar.hatBeta,scale]; rfl
  have cover (m) : D.coverSize m = C.coverSize m := by simp only [Calendar.coverSize,hat]
  have sides (m p) : (C.schedule.side m 0).val ≤ (D.schedule.side m p).val := by
    simp only [Schedule.side,PNat.mul_coe,den]
    exact Nat.mul_le_mul_right _ (hhead.trans (hinc.monotone (Nat.zero_le p)))
  change D.Fits
  refine { h with mesh := ?_, delayed := ?_, smallField := ?_, sizeT := ?_, fitsPatch := ?_ }
  · have blocks : D.schedule.block = C.schedule.block := rfl
    simpa only [Schedule.Gentle,scale,blocks] using h.mesh
  · intro m; rw [hat]; exact h.delayed m
  · intro m; simpa only [Calendar.threshold,Calendar.hatCoupling,Calendar.monitor,hat] using h.smallField m
  · intro m p; rw [cover]; exact (h.sizeT m 0).trans (sides m p)
  · intro m p; exact (h.fitsPatch m 0).trans (sides (m+1) p)

/-- Every fitting calendar has a replacement with the supply arithmetic period
list and a doubling partner for each index. This constructs Fits, not Selected. -/
theorem exists_fits_doubling {G : Gauge} {C : Calendar G} (h : C.Fits) :
    ∃ D : Calendar G, D.Fits ∧ D.schedule.block = C.schedule.block ∧
      ∀ p, ∃ q, (D.schedule.period q).val = 2*(D.schedule.period p).val := by
  let M := (C.schedule.period 0).val
  let t := fun p => Supply.Program.page (M+p)
  have h4 (p) : 4 ∣ (t p).val := dvd_mul_right _ _
  have hinc : StrictMono (fun p => (t p).val) := by
    intro i j hij; change 4*(M+i+1) < 4*(M+j+1); omega
  refine ⟨withPeriods C t h4 hinc, fits_withPeriods h t h4 hinc ?_,rfl,?_⟩
  · change M ≤ 4*(M+0+1); omega
  · intro p; exact ⟨M+2*p+1,page_partner M p⟩

/-- Fits alone also allows no doubling pair whatsoever. All periods are four
times an odd integer and twice any one is divisible by eight. -/
theorem exists_fits_no_double {G : Gauge} {C : Calendar G} (h : C.Fits) :
    ∃ D : Calendar G, D.Fits ∧ D.schedule.block = C.schedule.block ∧
      ∀ p q, (D.schedule.period q).val ≠ 2*(D.schedule.period p).val := by
  let M := (C.schedule.period 0).val
  let t := fun p : ℕ => Supply.Program.page (2*(M+p))
  have h4 (p) : 4 ∣ (t p).val := dvd_mul_right _ _
  have hinc : StrictMono (fun p => (t p).val) := by
    intro i j hij; change 4*(2*(M+i)+1) < 4*(2*(M+j)+1); omega
  refine ⟨withPeriods C t h4 hinc, fits_withPeriods h t h4 hinc ?_,rfl,?_⟩
  · change M ≤ 4*(2*(M+0)+1); omega
  · intro p q; change 4*(2*(M+q)+1) ≠ 2*(4*(2*(M+p)+1)); omega

/-- Running and drift estimates are for actual bare couplings, also when the
target period is selected as a function of the cutoff. The band gives an
additional bound that can be intersected with the drift estimate. -/
theorem bare_spread {G : Gauge} {C : Family G} (h : C.Makes) (N p q : ℕ) :
    |C.beta N p - C.beta N q| ≤ min
      (2 * ∑ k ∈ Finset.range N, (C.path.levels.params (k+1)).drift)
      (3 * C.path.levels.clock.hatBeta N / 2) := by
  refine le_min (spread_le_drift h.wilson N p q N le_rfl) ?_
  obtain ⟨hp,hp'⟩ := (h.wilson.represents N p N le_rfl).band
  obtain ⟨hq,hq'⟩ := (h.wilson.represents N q N le_rfl).band
  change |C.path.β N p N - C.path.β N q N| ≤ _
  apply abs_le.mpr
  constructor <;> linarith

/-- Even the actual cumulative drift allowance cannot be little-o of inverse
four-volume if any one of its nonnegative allowances is strictly positive.
This statement concerns the allowance rather than the signed errors. -/
theorem cumulative_drift_small_iff {G : Gauge} (A : History G) (p : ℕ) :
    Tendsto (fun N => (2 * ∑ k ∈ Finset.range N, (A.levels.params (k+1)).drift) *
      ((A.S.side N p).val : ℝ)^4) atTop (nhds 0) ↔
      ∀ k : ℕ, (A.levels.params (k+1)).drift = 0 := by
  constructor
  · intro H k
    by_contra nev
    have hp := lt_of_le_of_ne (A.levels.params (k+1)).drift_ge (Ne.symm nev)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (H.eventually (gt_mem_nhds hp))
    let m := max N (k+1)
    have hsmall := hN m (le_max_left ..)
    have hkm : k ∈ Finset.range m := Finset.mem_range.mpr (lt_of_lt_of_le k.lt_succ_self (le_max_right ..))
    have hh := Finset.single_le_sum (f := fun i : ℕ => (A.levels.params (i+1)).drift)
      (fun i _ => (A.levels.params (i+1)).drift_ge) hkm
    have hside : 1 ≤ ((A.S.side m p).val : ℝ) := by exact_mod_cast (A.S.side m p).property
    have hb : (A.levels.params (k+1)).drift ≤ 2 * ∑ i ∈ Finset.range m, (A.levels.params (i+1)).drift := by linarith
    exact hsmall.not_ge (hb.trans (le_mul_of_one_le_right (hp.le.trans hb) (one_le_pow₀ hside)))
  · intro H
    simpa only [H,Finset.sum_const_zero,mul_zero,zero_mul] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0))

/-- The new sign input can equivalently be posed on two sums of signed
RG increment differences. Every term refers to the same fine cutoff. -/
theorem bracket_iff_signed {G : Gauge} {A : History G} (h : A.Selected) (N p j q : ℕ) :
    let differences := fun u v => ∑ k ∈ Finset.range N,
      ((A.β N u (k+1)-A.β N u k-G.slopeConstant*Real.log (A.S.block k).val) -
       (A.β N v (k+1)-A.β N v k-G.slopeConstant*Real.log (A.S.block k).val))
    A.β N p N ≤ A.β N j N ∧ A.β N j N ≤ A.β N q N ↔
      0 ≤ differences j p ∧ 0 ≤ differences q j := by
  dsimp only
  rw [← signed_spread h, ← signed_spread h]
  simp only [sub_nonneg]

/-- Zero defects, including a zero cumulative budget for the chosen cutoff,
give a same-coupling comparison at any two periods. -/
theorem equal_of_zero_drift {G : Gauge} {A : History G} (h : A.Selected) (N p q : ℕ)
    (hz : ∑ k ∈ Finset.range N, (A.levels.params (k+1)).drift = 0) :
    A.β N p N = A.β N q N := by
  have H := spread_le_drift h N p q N le_rfl
  rw [hz,mul_zero,abs_nonpos_iff,sub_eq_zero] at H
  exact H

/-- The sensitivity denominator can grow only linearly in the side (in fact
logarithmically). Hence it cannot rescue a constant absolute width. -/
theorem sensitivity_volume_lower {G : Gauge} {A : History G} (h : A.Selected)
    (hs : G.Simple) (N p q : ℕ) :
    let L : ℝ := (A.S.side N p).val
    let K := 8*A.levels.clock.bar + 8*G.slopeConstant + 1
    96*L^3/K ≤ 96*L^4/(4*A.β N q N+1) := by
  intro L K
  have hb := A.levels.clock.bar_pos
  have hslope := G.slopeConstant_pos hs
  have hd : 1 ≤ ((A.S.denominator N).val : ℝ) := by exact_mod_cast (A.S.denominator N).property
  have hp : 1 ≤ ((A.S.period p).val : ℝ) := by exact_mod_cast (A.S.period p).property
  have hdl : ((A.S.denominator N).val : ℝ) ≤ L := by
    change _ ≤ (((A.S.period p * A.S.denominator N).val : ℕ) : ℝ)
    simp only [PNat.mul_coe,Nat.cast_mul]
    exact le_mul_of_one_le_left (by positivity) hp
  have hL : 1 ≤ L := hd.trans hdl
  have hscale : A.S.scale N = Real.log ((A.S.denominator N).val : ℝ) := by
    simp only [Schedule.scale,Schedule.a,inv_inv]
  have hsc := (Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hd)).trans
    (show ((A.S.denominator N).val : ℝ)-1 ≤ L by linarith)
  obtain ⟨hlo,hhi⟩ := (h.represents N q N le_rfl).band
  change A.β N q N ≤ 2*(A.levels.clock.bar + G.slopeConstant*A.S.scale N) at hhi
  rw [hscale] at hhi
  have hdel := A.levels.fits.delayed N
  have hpos : 0 < 4*A.β N q N+1 := by linarith
  have hK : 0 < K := by dsimp [K]; positivity
  have hfac : 4*A.β N q N+1 ≤ K*L := by
    dsimp only [K]
    nlinarith only [hhi,mul_le_mul_of_nonneg_left hsc hslope.le,
      le_mul_of_one_le_right hb.le hL, hL]
  apply (div_le_div_iff₀ hK hpos).mpr
  calc
    _ ≤ (96*L^3)*(K*L) := mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = _ := by ring

open MeasureTheory Lattice Wilson

/-- The complementary upper bound for moving one arm in an unfavourable
direction. Only the positive part is paid, from the pointwise face-price cap. -/
theorem log_partition_one_sided (G : Gauge) (l : Side) (u v : ℝ) :
    Real.log (partition G l u) ≤ Real.log (partition G l v) +
      (2 * Fintype.card (Face (Per l)) : ℝ) * max 0 (v-u) := by
  let cost : ℝ := (2 * Fintype.card (Face (Per l)) : ℝ) * max 0 (v-u)
  have hp (U : Config G l) : bare u U ≤ Real.exp cost * bare v U := by
    have hE : energy U ≤ (2 * Fintype.card (Face (Per l)) : ℝ) := by
      unfold energy
      calc
        _ ≤ ∑ _p : Face (Per l), (2:ℝ) := Finset.sum_le_sum fun p _ => (G.price_range _).2
        _ = _ := by simp [mul_comm]
    have H := mul_le_mul (le_max_right (0:ℝ) (v-u)) hE (energy_nonneg U) (le_max_left ..)
    unfold bare
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp only [cost]
    linarith only [H, show (v-u)*energy U = v*energy U-u*energy U by ring,
      mul_comm (max 0 (v-u)) (2 * Fintype.card (Face (Per l)) : ℝ)]
  have H := integral_mono (bare_integrable u) ((bare_integrable v).const_mul (Real.exp cost)) hp
  rw [integral_const_mul] at H
  change partition G l u ≤ Real.exp cost * partition G l v at H
  have hz := Real.log_le_log (partition_pos u) H
  rw [Real.log_mul (Real.exp_pos _).ne' (partition_pos v).ne',Real.log_exp] at hz
  exact hz.trans_eq (add_comm ..)

/-- The mixed root contrast plus a one-sided price on each offending arm bounds
the vendor same-coupling partition contrast. The geometry is kept
explicit; this becomes the cube seed contrast only on a genuine doubled pair. -/
theorem root_contrast_without_bracket {G : Gauge} {A : History G} (h : A.Selected)
    (N p q : ℕ) (β : ℝ) :
    16*Real.log (partition G (A.S.side N p) β) - Real.log (partition G (A.S.side N q) β) ≤
      16*Real.log (∫ U, (A.rep N p 0).eval U ∂prior G (A.S.side 0 p)) -
        Real.log (∫ U, (A.rep N q 0).eval U ∂prior G (A.S.side 0 q)) +
      16*(2 * Fintype.card (Face (Per (A.S.side N p))) : ℝ) * max 0 (A.β N p N-β) +
        (2 * Fintype.card (Face (Per (A.S.side N q))) : ℝ) * max 0 (β-A.β N q N) := by
  rw [A.partition_eq h N p 0 (Nat.zero_le _),A.partition_eq h N q 0 (Nat.zero_le _)]
  linarith only [log_partition_one_sided G (A.S.side N p) β (A.β N p N),
    log_partition_one_sided G (A.S.side N q) (A.β N q N) β]

#print axioms log_partition_one_sided
#print axioms root_contrast_without_bracket
#print axioms bracket_iff_signed
#print axioms equal_of_zero_drift
#print axioms sensitivity_volume_lower
#print axioms bare_spread
#print axioms cumulative_drift_small_iff
#print axioms gate_first_le
#print axioms gate_not_inverse_fourth
#print axioms fits_withPeriods
#print axioms exists_fits_doubling
#print axioms exists_fits_no_double
#print axioms side_double_iff
#print axioms page_partner
#print axioms signed_spread
#print axioms spread_le_drift
#print axioms spread_running
#print axioms spread_le_gate
end NovemberBridge.HistoryCouplingSpread
