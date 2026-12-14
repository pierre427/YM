import MathIR.YM.WilsonDirectedThermalDecrement
import MathIR.YM.SU2HighIncomingPlaquetteEndpoint
import NovemberBridge.WilsonComplexSlabThermalDecrement
import NovemberBridge.WilsonMarkedPressureIncrement

/-!
# Incoming split for the corrected outgoing Wilson decrement

Apply the outgoing loss to the squared matrix elements. The high incoming
rows are controlled by a mixed cylinder difference. The low incoming rows
use the unmarked slow occupation and the mark's row bound.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.WilsonOutgoingMixedPressure

open ReflectedSlabTransferTrace WilsonThermalTransitionWindow WilsonMarkedShorterPeriod
open WilsonMarkedPressureIncrement WilsonComplexSlabThermalDecrement
open WilsonMarkedRectangularPressure WilsonMeshFirstThermalPressure
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2PhysicalTransferEigenbasis (physPosIdx)
open MathIR.YM.SU2HighIncomingPlaquetteEndpoint (ratio_smoothing)

section Spectral

variable {ι : Type*} [DecidableEq ι] (D : SpectralPairData ι)

private theorem loss_nonneg (d : ℕ) (i j : ι) :
    0 ≤ (1 - D.ρ j ^ d) * D.c i j :=
  mul_nonneg (sub_nonneg.mpr (D.pow_le_one' j d)) (D.c_nonneg i j)

omit [DecidableEq ι] in
private theorem loss_le (d : ℕ) (i j : ι) :
    (1 - D.ρ j ^ d) * D.c i j ≤ D.c i j :=
  mul_le_of_le_one_left (D.c_nonneg i j) (sub_le_self _ (D.pow_nonneg' j d))

/-- Apply the outgoing loss to the squared matrix coefficients, keeping the
incoming spectrum, vacuum index and row and column bounds. -/
def outgoingLossData (d : ℕ) : SpectralPairData ι :=
  { D with
    c := fun i j => (1 - D.ρ j ^ d) * D.c i j
    c_nonneg := loss_nonneg D d
    row_summable := fun i => (D.row_summable i).of_nonneg_of_le (loss_nonneg D d i) (loss_le D d i)
    row_le := fun i =>
      (((D.row_summable i).of_nonneg_of_le (loss_nonneg D d i) (loss_le D d i)).tsum_le_tsum
        (loss_le D d i) (D.row_summable i)).trans (D.row_le i)
    col_summable := fun j => (D.col_summable j).of_nonneg_of_le
      (fun i => loss_nonneg D d i j) (fun i => loss_le D d i j)
    col_le := fun j =>
      (((D.col_summable j).of_nonneg_of_le (fun i => loss_nonneg D d i j)
        (fun i => loss_le D d i j)).tsum_le_tsum (fun i => loss_le D d i j)
          (D.col_summable j)).trans (D.col_le j) }

private theorem inner_loss (q d : ℕ) (i : ι) :
    (outgoingLossData D d).inner q i = D.inner q i - D.inner (q+d) i := by
  unfold SpectralPairData.inner
  rw [← (D.summable_row_pow q i).tsum_sub (D.summable_row_pow (q+d) i)]
  apply tsum_congr
  intro j
  dsimp only [outgoingLossData]
  rw [pow_add]
  ring

private theorem exRow_loss (q d : ℕ) (i : ι) :
    (outgoingLossData D d).exRow q i = D.exRow q i - D.exRow (q+d) i := by
  have hs (n : ℕ) : Summable (fun j => if j = D.i₀ then 0 else D.ρ j ^ n * D.c i j) :=
    D.summable_ite (fun j => mul_nonneg (D.pow_nonneg' j _) (D.c_nonneg i j))
      (D.summable_row_pow n i)
  unfold SpectralPairData.exRow
  rw [← (hs q).tsum_sub (hs (q+d))]
  apply tsum_congr
  intro j
  dsimp only [outgoingLossData]
  by_cases hj : j = D.i₀
  · simp [hj]
  · simp only [hj, if_false, pow_add]
    ring

private theorem numer_summable {p : ℕ} (hp : 2 ≤ p) (q : ℕ) :
    Summable (fun i => D.ρ i ^ p * D.inner q i) :=
  ((D.summable_pow hp).mul_right D.B).of_nonneg_of_le
    (fun i => mul_nonneg (D.pow_nonneg' i _) (D.inner_nonneg q i))
    (fun i => mul_le_mul_of_nonneg_left (D.inner_le q i) (D.pow_nonneg' i _))

private theorem bss_summable {p : ℕ} (hp : 2 ≤ p) (q : ℕ) :
    Summable (fun i => if i = D.i₀ then 0 else D.ρ i ^ p * D.exRow q i) :=
  D.summable_ite (fun i => mul_nonneg (D.pow_nonneg' i _) (D.exRow_nonneg q i))
    (((D.summable_pow hp).mul_right D.B).of_nonneg_of_le
      (fun i => mul_nonneg (D.pow_nonneg' i _) (D.exRow_nonneg q i))
      (fun i => mul_le_mul_of_nonneg_left (D.exRow_le q i) (D.pow_nonneg' i _)))

theorem numer_outgoingLossData {p : ℕ} (hp : 2 ≤ p) (q d : ℕ) :
    (outgoingLossData D d).numer p q = D.numer p q - D.numer p (q+d) := by
  unfold SpectralPairData.numer
  rw [← (numer_summable D hp q).tsum_sub (numer_summable D hp (q+d))]
  apply tsum_congr
  intro i
  change D.ρ i ^ p * (outgoingLossData D d).inner q i =
    D.ρ i ^ p * D.inner q i - D.ρ i ^ p * D.inner (q+d) i
  rw [inner_loss, mul_sub]

theorem bss_outgoingLossData {p : ℕ} (hp : 2 ≤ p) (q d : ℕ) :
    (outgoingLossData D d).bss p q = D.bss p q - D.bss p (q+d) := by
  unfold SpectralPairData.bss
  rw [← (bss_summable D hp q).tsum_sub (bss_summable D hp (q+d))]
  apply tsum_congr
  intro i
  change (if i = D.i₀ then 0 else D.ρ i ^ p * (outgoingLossData D d).exRow q i) =
    (if i = D.i₀ then 0 else D.ρ i ^ p * D.exRow q i) -
      (if i = D.i₀ then 0 else D.ρ i ^ p * D.exRow (q+d) i)
  by_cases hi : i = D.i₀ <;> simp [exRow_loss, hi, mul_sub]

private theorem mixedLoss_bounds_earlier_numer
    {p : ℕ} (hp : 2 ≤ p) (q u v m b : ℕ) :
    let G := outgoingLossData D b
    let X := G.numer (p + u) (q + v) - G.numer (p + u + m) (q + v)
    let A := min 1 ((m : ℝ) / ((u : ℝ) + 1))
    let B := min 1 ((b : ℝ) / ((v : ℝ) + 1))
    0 ≤ X ∧ X ≤ A * B * D.numer p q := by
  intro G X A B
  have hA : 0 ≤ A := le_min zero_le_one (by positivity)
  have hB (j : ι) : D.ρ j ^ v * (1 - D.ρ j ^ b) ≤ B :=
    le_min (mul_le_one₀ (D.pow_le_one' j _) (sub_nonneg.mpr (D.pow_le_one' j _))
      (sub_le_self _ (D.pow_nonneg' j _)))
      (ratio_smoothing (D.ρ_nonneg j) (D.ρ_le_one j) v b)
  have hInner (i : ι) : G.inner (q + v) i ≤ B * D.inner q i := by
    unfold SpectralPairData.inner
    rw [← tsum_mul_left]
    apply (G.summable_row_pow (q + v) i).tsum_le_tsum _
      ((D.summable_row_pow q i).mul_left B)
    intro j
    change D.ρ j ^ (q + v) * ((1 - D.ρ j ^ b) * D.c i j) ≤ _
    calc
      _ = (D.ρ j ^ v * (1 - D.ρ j ^ b)) * (D.ρ j ^ q * D.c i j) := by
        rw [pow_add]
        ring
      _ ≤ B * (D.ρ j ^ q * D.c i j) :=
        mul_le_mul_of_nonneg_right (hB j)
          (mul_nonneg (D.pow_nonneg' j q) (D.c_nonneg i j))
  let L (i : ι) := D.ρ i ^ (p + u) * (1 - D.ρ i ^ m) * G.inner (q + v) i
  have hL (i : ι) : 0 ≤ L i :=
    mul_nonneg (mul_nonneg (D.pow_nonneg' i _) (sub_nonneg.mpr (D.pow_le_one' i _)))
      (G.inner_nonneg _ _)
  have hLsum : X = ∑' i, L i := by
    dsimp only [X, SpectralPairData.numer]
    rw [← (numer_summable G (by omega : 2 ≤ p + u) (q + v)).tsum_sub
      (numer_summable G (by omega : 2 ≤ p + u + m) (q + v))]
    apply tsum_congr
    intro i
    change D.ρ i ^ (p + u) * G.inner (q + v) i -
      D.ρ i ^ (p + u + m) * G.inner (q + v) i = L i
    dsimp only [L]
    rw [pow_add _ (p + u) m]
    ring
  rw [hLsum]
  refine ⟨tsum_nonneg hL, ?_⟩
  unfold SpectralPairData.numer
  rw [← tsum_mul_left]
  have hLle (i : ι) : L i ≤ A * B * (D.ρ i ^ p * D.inner q i) := by
    have hUpper : D.ρ i ^ u * (1 - D.ρ i ^ m) ≤ A :=
      le_min (mul_le_one₀ (D.pow_le_one' i _) (sub_nonneg.mpr (D.pow_le_one' i _))
        (sub_le_self _ (D.pow_nonneg' i _)))
        (ratio_smoothing (D.ρ_nonneg i) (D.ρ_le_one i) u m)
    have hFactor : 0 ≤ D.ρ i ^ u * (1 - D.ρ i ^ m) :=
      mul_nonneg (D.pow_nonneg' i _) (sub_nonneg.mpr (D.pow_le_one' i _))
    calc
      L i = D.ρ i ^ p * (D.ρ i ^ u * (1 - D.ρ i ^ m) * G.inner (q + v) i) := by
        dsimp only [L]
        rw [pow_add]
        ring
      _ ≤ D.ρ i ^ p * (A * (B * D.inner q i)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hUpper (hInner i) (G.inner_nonneg _ _)
          (show 0 ≤ A from hA)) (D.pow_nonneg' i _)
      _ = _ := by ring
  have hsum := (numer_summable D hp q).mul_left (A * B)
  exact (hsum.of_nonneg_of_le hL hLle).tsum_le_tsum hLle hsum

/-- Unmarked nonvacuum occupation above the incoming transfer cutoff. -/
def slowOccupation (p : ℕ) (cap : ℝ) : ℝ :=
  ∑' i, if i = D.i₀ then 0 else if cap < D.ρ i then D.ρ i ^ p else 0

private theorem occupation_summable {p : ℕ} (hp : 2 ≤ p) (cap : ℝ) :
    Summable (fun i => if i = D.i₀ then 0 else if cap < D.ρ i then D.ρ i ^ p else 0) :=
  D.summable_ite (fun i => by split_ifs <;> first | exact le_rfl | exact D.pow_nonneg' i _)
    ((D.summable_pow hp).of_nonneg_of_le
      (fun i => by split_ifs <;> first | exact le_rfl | exact D.pow_nonneg' i _)
      (fun i => by split_ifs <;> first | exact le_rfl | exact D.pow_nonneg' i _))

private theorem lossRow_le (q d : ℕ) (i : ι) :
    (outgoingLossData D d).exRow q i ≤
      ((d : ℝ) / ((q : ℝ)+1)) * D.B := by
  let C := ((d : ℝ) / ((q : ℝ)+1))
  have hC : 0 ≤ C := by unfold C; positivity
  apply ((outgoingLossData D d).exRow_le_inner q i).trans
  unfold SpectralPairData.inner
  refine (((outgoingLossData D d).summable_row_pow q i).tsum_le_tsum ?_
    ((D.row_summable i).mul_left C)).trans ?_
  · intro j
    change D.ρ j ^ q * ((1 - D.ρ j ^ d)*D.c i j) ≤ C*D.c i j
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ratio_smoothing (D.ρ_nonneg j) (D.ρ_le_one j) q d)
      (D.c_nonneg i j)
  · rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (D.row_le i) hC

private theorem low_loss_le {p : ℕ} (hp : 2 ≤ p) (q d : ℕ) (cap : ℝ) :
    lowIncoming (outgoingLossData D d) p q cap ≤
      (((d : ℝ) / ((q : ℝ)+1)) * D.B) * slowOccupation D p cap := by
  let C := ((d : ℝ) / ((q : ℝ)+1)) * D.B
  let T := outgoingLossData D d
  let f (i : ι) := if i = D.i₀ then 0 else if cap < D.ρ i then D.ρ i ^ p * T.exRow q i else 0
  have hrow (i : ι) : 0 ≤ D.ρ i ^ p * T.exRow q i :=
    mul_nonneg (D.pow_nonneg' i _) (T.exRow_nonneg q i)
  have hf : Summable f := (bss_summable T hp q).of_nonneg_of_le
    (fun i => by dsimp [f]; split_ifs <;> first | exact le_rfl | exact hrow i)
    (fun i => by
      change f i ≤ if i = D.i₀ then 0 else D.ρ i ^ p * T.exRow q i
      dsimp only [f]
      split_ifs <;> first | exact le_rfl | exact hrow i)
  unfold lowIncoming slowOccupation
  rw [← tsum_mul_left]
  refine hf.tsum_le_tsum ?_ ((occupation_summable D hp cap).mul_left C)
  intro i
  change f i ≤ C * (if i = D.i₀ then 0 else if cap < D.ρ i then D.ρ i ^ p else 0)
  by_cases hi : i = D.i₀
  · simp [f, hi]
  by_cases hc : cap < D.ρ i
  · simp only [f, if_neg hi, if_pos hc]
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (lossRow_le D q d i) (D.pow_nonneg' i _)
  · simp [f, hi, hc]

private theorem slowOccupation_le_longer {p : ℕ} (hp : 2 ≤ p) (r : ℕ)
    {cap : ℝ} (hc : 0 < cap) :
    slowOccupation D p cap ≤ (cap^r)⁻¹ * slowOccupation D (p+r) cap := by
  unfold slowOccupation
  rw [← tsum_mul_left]
  refine (occupation_summable D hp cap).tsum_le_tsum ?_
    ((occupation_summable D (by omega : 2 ≤ p+r) cap).mul_left (cap^r)⁻¹)
  intro i
  by_cases hi : i = D.i₀
  · simp [hi]
  by_cases hj : cap < D.ρ i
  · simp only [if_neg hi, if_pos hj]
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ (pow_pos hc r)).mpr
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hj.le r) (D.pow_nonneg' i p)
  · simp [hi, hj]

private theorem lossRow_le_smoothed (a q d : ℕ) (ha : a ≤ q) (i : ι) :
    (outgoingLossData D d).exRow q i ≤
      ((d : ℝ) / (((q-a : ℕ) : ℝ)+1)) * D.exRow a i := by
  let T := outgoingLossData D d
  let C := ((d : ℝ) / (((q-a : ℕ) : ℝ)+1))
  have hs (G : SpectralPairData ι) (r : ℕ) : Summable
      (fun j => if j = G.i₀ then 0 else G.ρ j ^ r * G.c i j) :=
    G.summable_ite (fun j => mul_nonneg (G.pow_nonneg' j _) (G.c_nonneg i j))
      (G.summable_row_pow r i)
  change T.exRow q i ≤ C * D.exRow a i
  unfold SpectralPairData.exRow
  rw [← tsum_mul_left]
  refine (hs T q).tsum_le_tsum ?_ ((hs D a).mul_left C)
  intro j
  change (if j = D.i₀ then 0 else D.ρ j ^ q * ((1-D.ρ j ^ d)*D.c i j)) ≤
    C * (if j = D.i₀ then 0 else D.ρ j ^ a * D.c i j)
  by_cases hj : j = D.i₀
  · simp [hj]
  simp only [if_neg hj]
  have hpow : D.ρ j ^ q = D.ρ j ^ a * D.ρ j ^ (q-a) := by rw [← pow_add, Nat.add_sub_of_le ha]
  rw [hpow]
  calc
    _ = (D.ρ j ^ (q-a)*(1-D.ρ j ^ d)) * (D.ρ j ^ a*D.c i j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (ratio_smoothing (D.ρ_nonneg j) (D.ρ_le_one j) (q-a) d)
      (mul_nonneg (D.pow_nonneg' j _) (D.c_nonneg i j))

private theorem lowIncoming_summable {p : ℕ} (hp : 2 ≤ p) (q : ℕ) (cap : ℝ) :
    Summable (fun i => if i = D.i₀ then 0 else
      if cap < D.ρ i then D.ρ i ^ p * D.exRow q i else 0) := by
  apply (bss_summable D hp q).of_nonneg_of_le
  · intro i
    split_ifs <;> first | exact le_rfl | exact mul_nonneg (D.pow_nonneg' i _) (D.exRow_nonneg q i)
  · intro i
    split_ifs <;> first | exact le_rfl | exact mul_nonneg (D.pow_nonneg' i _) (D.exRow_nonneg q i)

private theorem low_loss_le_samePeriodMarked {p : ℕ} (hp : 2 ≤ p) {a q : ℕ} (ha : a ≤ q)
    (d : ℕ) {cap : ℝ} (hc : 0 < cap) :
    lowIncoming (outgoingLossData D d) p q cap ≤
      ((d : ℝ) / (((q-a : ℕ) : ℝ)+1)) * (cap^(q-a))⁻¹ *
        lowIncoming D (p+(q-a)) a cap := by
  let T := outgoingLossData D d
  let C := ((d : ℝ) / (((q-a : ℕ) : ℝ)+1))
  unfold lowIncoming
  rw [← tsum_mul_left]
  refine (lowIncoming_summable T hp q cap).tsum_le_tsum ?_
    ((lowIncoming_summable D (by omega : 2 ≤ p+(q-a)) a cap).mul_left (C*(cap^(q-a))⁻¹))
  intro i
  change (if i = D.i₀ then 0 else if cap < D.ρ i then D.ρ i ^ p * T.exRow q i else 0) ≤
    C*(cap^(q-a))⁻¹ *
      (if i = D.i₀ then 0 else if cap < D.ρ i then D.ρ i ^ (p+(q-a))*D.exRow a i else 0)
  by_cases hi : i = D.i₀
  · simp [hi]
  by_cases hlow : cap < D.ρ i
  · simp only [if_neg hi, if_pos hlow]
    have hpre : D.ρ i ^ p ≤ (cap^(q-a))⁻¹ * D.ρ i ^ (p+(q-a)) := by
      rw [← div_eq_inv_mul]
      apply (le_div_iff₀ (pow_pos hc _)).mpr
      rw [pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hlow.le _) (D.pow_nonneg' i _)
    calc
      _ ≤ D.ρ i ^ p * (C*D.exRow a i) :=
        mul_le_mul_of_nonneg_left (lossRow_le_smoothed D a q d ha i) (D.pow_nonneg' i _)
      _ ≤ ((cap^(q-a))⁻¹ * D.ρ i ^ (p+(q-a))) * (C*D.exRow a i) :=
        mul_le_mul_of_nonneg_right hpre (mul_nonneg (by dsimp [C]; positivity) (D.exRow_nonneg a i))
      _ = _ := by ring
  · simp [hi, hlow]

private theorem high_loss_le {p m : ℕ} (hp : 2 ≤ p) (hm : 0 < m)
    (q d : ℕ) {Z cap : ℝ} (hZ : 0 ≤ Z) (hc0 : 0 < cap) (hc1 : cap < 1) :
    ((outgoingLossData D d).bss (p+m) q - lowIncoming (outgoingLossData D d) (p+m) q cap) / Z ≤
      (cap^m / (1-cap^m)) * markedShorteningExcess (outgoingLossData D d) p q m Z := by
  have hc : 0 < 1-cap^m := sub_pos.mpr (pow_lt_one₀ hc0.le hc1 (Nat.ne_of_gt hm))
  rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm _ (1-cap^m)]
  exact highIncoming_mul_le_markedShorteningExcess _ hp hZ hc0.le hc1.le

/-- The low term can use a positively separated marked reference on the
native period, avoiding the pointwise bound on the mark. -/
theorem spectralOutgoingLoss_le_lowMarked_add_mixed {p m a q : ℕ}
    (hp : 2 ≤ p) (hm : 0 < m) (ha : a ≤ q) (d : ℕ) {Z cap : ℝ} (hZ : 0 ≤ Z)
    (hc0 : 0 < cap) (hc1 : cap < 1) :
    ((outgoingLossData D d).bss (p+m) q) / Z ≤
     ((d : ℝ) / (((q-a : ℕ) : ℝ)+1)) * (cap^(q-a))⁻¹ *
       (lowIncoming D (p+m+(q-a)) a cap / Z) +
     (cap^m / (1-cap^m)) * markedShorteningExcess (outgoingLossData D d) p q m Z := by
  have hhi := high_loss_le D hp hm q d hZ hc0 hc1
  rw [sub_div] at hhi
  have hlo := div_le_div_of_nonneg_right
    (low_loss_le_samePeriodMarked D (by omega : 2 ≤ p+m) ha d hc0) hZ
  rw [mul_div_assoc] at hlo
  linarith only [hhi, hlo]

/-- The long incoming arm pays the bare slow occupation of the original
period and a mixed shortening contrast of the same mark. -/
theorem spectralOutgoingLoss_le_slowOccupation_add_mixed {p m : ℕ}
    (hp : 2 ≤ p) (hm : 0 < m) (q d r : ℕ) {Z cap : ℝ} (hZ : 0 ≤ Z)
    (hc0 : 0 < cap) (hc1 : cap < 1) :
    ((outgoingLossData D d).bss (p+m) q) / Z ≤
      (((d : ℝ) / ((q : ℝ)+1)) * D.B) * (cap^r)⁻¹ *
        (slowOccupation D (p+m+r) cap / Z) +
      (cap^m / (1-cap^m)) * markedShorteningExcess (outgoingLossData D d) p q m Z := by
  let T := outgoingLossData D d
  let C := ((d : ℝ) / ((q : ℝ)+1)) * D.B
  have hC : 0 ≤ C := mul_nonneg (by positivity) ((tsum_nonneg (D.c_nonneg D.i₀)).trans (D.row_le D.i₀))
  have hhigh := high_loss_le D hp hm q d hZ hc0 hc1
  have hlow := (low_loss_le D (by omega : 2 ≤ p+m) q d cap).trans
    (mul_le_mul_of_nonneg_left (slowOccupation_le_longer D (by omega : 2 ≤ p+m) r hc0) hC)
  have hlow' := div_le_div_of_nonneg_right hlow hZ
  change T.bss (p+m) q / Z ≤ C * _ * _ + _
  rw [sub_div] at hhigh
  have hlow'' : lowIncoming T (p+m) q cap / Z ≤
      C * (cap^r)⁻¹ * (slowOccupation D (p+m+r) cap / Z) :=
    hlow'.trans_eq (by simp only [mul_div_assoc, mul_assoc, C])
  linarith only [hhigh, hlow'']

end Spectral

section Wilson

variable (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}

local notation "S" => NovSpatialTorus l
local notation "Z" => normPartition l hβ

/-- Both arm losses on the same mark. Neither vacuum arm contributes to
this mixed difference. -/
def complexMixedCylinderContrast (F : ComplexSlabMark S w) (p q m d : ℕ) : ℝ :=
  (complexShorterMarked l hβ F p q - complexShorterMarked l hβ F p (q+d)) -
  (complexShorterMarked l hβ F (p+m) q - complexShorterMarked l hβ F (p+m) (q+d))

theorem complexMixedCylinderContrast_eq_corrected_diff (F : ComplexSlabMark S w) (p q m d : ℕ) :
    complexMixedCylinderContrast l hβ F p q m d =
      complexOutgoingThermalDecrement l hβ F p q d -
        complexOutgoingThermalDecrement l hβ F (p+m) q d := by
  unfold complexMixedCylinderContrast complexOutgoingThermalDecrement
  ring

/-- On the actual Wilson cylinder both leg increments can be paid by
earlier reserves, leaving a single rectangular marked reference with the
original normalization. Either coefficient is capped at one, so one
leg can be left at the tested separation. -/
theorem complexMixedCylinderContrast_bounds_earlierMarked
    (F : ComplexSlabMark S w) {p : ℕ} (hp : 2 ≤ p) (q u v m b : ℕ) :
    let A := min 1 ((m : ℝ) / ((u : ℝ) + 1))
    let B := min 1 ((b : ℝ) / ((v : ℝ) + 1))
    0 ≤ complexMixedCylinderContrast l hβ F (p + u) (q + v) m b ∧
      complexMixedCylinderContrast l hβ F (p + u) (q + v) m b ≤
        A * B * complexShorterMarked l hβ F p q := by
  intro A B
  let R := unitCapSpecData l hβ F.rePart F.re_gaugeInvariant
  let I := unitCapSpecData l hβ F.imPart F.im_gaugeInvariant
  let T := normPartition l hβ l.val
  let X (D : SpectralPairData (physPosIdx S hβ)) :=
    (outgoingLossData D b).numer (p + u) (q + v) -
      (outgoingLossData D b).numer (p + u + m) (q + v)
  have hT : 0 ≤ T := tsum_nonneg (fun i => R.pow_nonneg' i _)
  have hR := mixedLoss_bounds_earlier_numer R hp q u v m b
  have hI := mixedLoss_bounds_earlier_numer I hp q u v m b
  change 0 ≤ X R ∧ X R ≤ A * B * R.numer p q at hR
  change 0 ≤ X I ∧ X I ≤ A * B * I.numer p q at hI
  have hX : complexMixedCylinderContrast l hβ F (p + u) (q + v) m b = (X R + X I) / T := by
    simp only [X, numer_outgoingLossData _ (show 2 ≤ p + u by omega),
      numer_outgoingLossData _ (show 2 ≤ p + u + m by omega)]
    unfold complexMixedCylinderContrast complexShorterMarked
    dsimp only [R, I, T]
    ring
  rw [hX]
  refine ⟨div_nonneg (add_nonneg hR.1 hI.1) hT, ?_⟩
  change _ ≤ A * B * ((R.numer p q + I.numer p q) / T)
  rw [← mul_div_assoc, mul_add]
  exact div_le_div_of_nonneg_right (add_le_add hR.2 hI.2) hT

/-- Bare slow incoming occupation on the actual physical spectrum. -/
def nativeSlowOccupation (cap : ℝ) : ℝ :=
  (∑' i : physPosIdx S hβ, if i = topIdx l hβ then 0 else
    if cap < normEig l hβ i then normEig l hβ i ^ l.val else 0) / Z l.val

/-- Four positive-lag actual Wilson cylinders read the high-energy budget.
No stationary-path correlation is needed for this mixed difference. -/
theorem complexMixedCylinderContrast_eq_cylinders (F : ComplexSlabMark S w)
    {p q m d : ℕ} (hp : 2 ≤ p) (hq : 1 ≤ q) :
    let R := 2*w+p+q
    let M (T u : ℕ) (h : 2*w+u < T) :=
      (Z T / Z l.val) * complexCylinderPair l (β := β) F T u h
    complexMixedCylinderContrast l hβ F p q m d =
      (M R q (by omega) - M (R+d) (q+d) (by omega)) -
        (M (R+m) q (by omega) - M (R+m+d) (q+d) (by omega)) := by
  dsimp only
  unfold complexMixedCylinderContrast
  rw [complexShorterMarked_eq_cylinderPair l hβ F hp hq (R := 2*w+p+q) (by omega),
    complexShorterMarked_eq_cylinderPair l hβ F hp (by omega : 1 ≤ q+d)
      (R := 2*w+p+q+d) (by omega),
    complexShorterMarked_eq_cylinderPair l hβ F (by omega : 2 ≤ p+m) hq
      (R := 2*w+p+q+m) (by omega),
    complexShorterMarked_eq_cylinderPair l hβ F (by omega : 2 ≤ p+m) (by omega : 1 ≤ q+d)
      (R := 2*w+p+q+m+d) (by omega)]

/-- Quantitative high and low bounds on the actual outgoing decrement at
an incoming arm whose first reference is the native period. The exponent
on the bare slow occupation spans only the slab width and outgoing lag. -/
theorem complexOutgoingThermalDecrement_le_slowOccupation_add_mixed
    (F : ComplexSlabMark S w) {p q m d : ℕ} (hp : 2 ≤ p) (hm : 0 < m)
    (hlen : p+m+2*w+q = l.val) {cap : ℝ} (hc0 : 0 < cap) (hc1 : cap < 1) :
    complexOutgoingThermalDecrement l hβ F (p+m) q d ≤
      (((d : ℝ) / ((q : ℝ)+1)) * (F.rePart.bound^2 + F.imPart.bound^2)) *
        (cap^(2*w+q))⁻¹ * nativeSlowOccupation l hβ cap +
      (cap^m / (1-cap^m)) * complexMixedCylinderContrast l hβ F p q m d := by
  let Re := unitCapSpecData l hβ F.rePart F.re_gaugeInvariant
  let Im := unitCapSpecData l hβ F.imPart F.im_gaugeInvariant
  have hZ : 0 ≤ Z l.val := tsum_nonneg (fun i => Re.pow_nonneg' i _)
  have hr := spectralOutgoingLoss_le_slowOccupation_add_mixed Re hp hm q d (2*w+q) hZ hc0 hc1
  have hi := spectralOutgoingLoss_le_slowOccupation_add_mixed Im hp hm q d (2*w+q) hZ hc0 hc1
  have hperiod : p+m+(2*w+q) = l.val := by omega
  have hshort : 2 ≤ p+m := by omega
  rw [hperiod, bss_outgoingLossData Re hshort] at hr
  rw [hperiod, bss_outgoingLossData Im hshort] at hi
  rw [complexOutgoingThermalDecrement_eq_excited l hβ F hshort q d , add_div]
  have hOcc (n : ℕ) : slowOccupation Im n cap = slowOccupation Re n cap := rfl
  rw [hOcc] at hi
  simp only [markedShorteningExcess, numer_outgoingLossData Re hp, numer_outgoingLossData Re hshort] at hr
  simp only [markedShorteningExcess, numer_outgoingLossData Im hp, numer_outgoingLossData Im hshort] at hi
  unfold nativeSlowOccupation complexMixedCylinderContrast complexShorterMarked
  change _ ≤ _ * _ * (slowOccupation Re l.val cap / Z l.val) +
    (cap^m/(1-cap^m)) *
      (((Re.numer p q + Im.numer p q)/Z l.val - (Re.numer p (q+d) + Im.numer p (q+d))/Z l.val) -
       ((Re.numer (p+m) q + Im.numer (p+m) q)/Z l.val -
          (Re.numer (p+m) (q+d) + Im.numer (p+m) (q+d))/Z l.val))
  have hRe : Re.B = F.rePart.bound^2 := rfl
  have hIm : Im.B = F.imPart.bound^2 := rfl
  rw [← hRe, ← hIm]
  refine (add_le_add hr hi).trans_eq ?_
  ring

/-- The outgoing loss uses the existing low-energy marked mass at a
positive earlier lag, with the same period, coupling and literal mark.
The mixed high term still uses only positive-lag cylindrical moments. -/
theorem complexOutgoingThermalDecrement_le_lowMarked_add_mixed
    (F : ComplexSlabMark S w) {p a q m d : ℕ} (hp : 2 ≤ p) (hm : 0 < m)
    (ha : a ≤ q)
    (hlen : p+m+2*w+q = l.val) {cap : ℝ} (hc0 : 0 < cap) (hc1 : cap < 1) :
    complexOutgoingThermalDecrement l hβ F (p+m) q d ≤
      ((d : ℝ) / (((q-a : ℕ) : ℝ)+1)) * (cap^(q-a))⁻¹ *
        complexLowIncoming l hβ F a (-Real.log cap) +
      (cap^m / (1-cap^m)) * complexMixedCylinderContrast l hβ F p q m d := by
  let Re := unitCapSpecData l hβ F.rePart F.re_gaugeInvariant
  let Im := unitCapSpecData l hβ F.imPart F.im_gaugeInvariant
  have hZ : 0 ≤ Z l.val := tsum_nonneg (fun i => Re.pow_nonneg' i _)
  have hr := spectralOutgoingLoss_le_lowMarked_add_mixed Re hp hm ha d hZ hc0 hc1
  have hi := spectralOutgoingLoss_le_lowMarked_add_mixed Im hp hm ha d hZ hc0 hc1
  have hperiod : p+m+(q-a) = l.val-2*w-a := by omega
  have hshort : 2 ≤ p+m := by omega
  rw [hperiod, bss_outgoingLossData Re hshort] at hr
  rw [hperiod, bss_outgoingLossData Im hshort] at hi
  rw [complexOutgoingThermalDecrement_eq_excited l hβ F hshort q d, add_div]
  simp only [markedShorteningExcess, numer_outgoingLossData Re hp, numer_outgoingLossData Re hshort] at hr
  simp only [markedShorteningExcess, numer_outgoingLossData Im hp, numer_outgoingLossData Im hshort] at hi
  unfold complexLowIncoming complexMixedCylinderContrast complexShorterMarked
  rw [neg_neg, Real.exp_log hc0]
  change _ ≤ _ *
    ((lowIncoming Re (l.val-2*w-a) a cap + lowIncoming Im (l.val-2*w-a) a cap)/Z l.val) +
    (cap^m/(1-cap^m)) *
      (((Re.numer p q + Im.numer p q)/Z l.val - (Re.numer p (q+d) + Im.numer p (q+d))/Z l.val) -
       ((Re.numer (p+m) q + Im.numer (p+m) q)/Z l.val -
          (Re.numer (p+m) (q+d) + Im.numer (p+m) (q+d))/Z l.val))
  refine (add_le_add hr hi).trans_eq ?_
  ring

end Wilson

section AbstractDiagnostic

open MathIR.YM.WilsonDirectedThermalDecrement

private def twoModeEigen (x : ℝ) (i : Fin 2) : ℝ := if i = 0 then 1 else x
private def excitedDiagonal (i j : Fin 2) : ℝ := if i = 1 ∧ j = 1 then 1 else 0

/-- In a two-mode spectral diagnostic both stationary vacuum launch
channels are zero at every lag, but the corrected decrement remains
one eighteenth when the arms and stride are scaled by the same n.
This only uses abstract spectral weights. -/
theorem zeroLaunch_nonzeroOutgoingLoss (x : ℝ) (n : ℕ) (hx : x^n = 1/2) :
    (∀ q : ℕ, forwardVacuumLaunch (twoModeEigen x) excitedDiagonal 0 q = 0) ∧
    (∀ q : ℕ, forwardVacuumLaunch (twoModeEigen x) (fun i j => excitedDiagonal j i) 0 q = 0) ∧
    (excitedNumerator (twoModeEigen x) excitedDiagonal 0 (2*n) n -
      excitedNumerator (twoModeEigen x) excitedDiagonal 0 (2*n) (n+n)) /
      (∑' i : Fin 2, twoModeEigen x i ^ (3*n)) = 1/18 := by
  refine ⟨?_, ?_, ?_⟩
  · intro q
    simp [forwardVacuumLaunch, excitedDiagonal, tsum_fintype]
  · intro q
    simp [forwardVacuumLaunch, excitedDiagonal, tsum_fintype]
  · norm_num [excitedNumerator, twoModeEigen, excitedDiagonal, tsum_fintype,
      Fin.sum_univ_two, Nat.mul_comm 2 n, Nat.mul_comm 3 n, pow_mul, pow_add, hx]

end AbstractDiagnostic

#print axioms complexMixedCylinderContrast_eq_cylinders
#print axioms complexMixedCylinderContrast_bounds_earlierMarked
#print axioms complexOutgoingThermalDecrement_le_slowOccupation_add_mixed
#print axioms complexOutgoingThermalDecrement_le_lowMarked_add_mixed
#print axioms zeroLaunch_nonzeroOutgoingLoss

end NovemberBridge.WilsonOutgoingMixedPressure
