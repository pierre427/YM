import NovemberBridge.ReflectedSlabTransferTrace
import NovemberBridge.FamilyOWordSlabMark

/-!
# Marked low-frequency thermal transitions on the Wilson torus

The reflected first difference is signed. Downward energy transitions
contribute nonpositively and equal energies cancel. Starting from a positive
reference separation, transitions with energy increment at least the
transfer gap carry the full decaying rate. Only marked excited-to-excited
transitions below that rate contribute to the remainder.

The gap-free comparison retains the actual vacuum-launch difference, drops
the nonpositive vacuum-arrival correction, and bounds the remaining marked
thermal contribution by the reference moment divided by the translate index
on a seam-compatible native ray.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.WilsonThermalTransitionWindow

open ReflectedSlabTransferTrace

section Spectral

variable {ι : Type*} [DecidableEq ι] (D : SpectralPairData ι)

/-- The unnormalized marked weight of one transition at the fitted separation. -/
def pairWeight (L k : ℕ) (i j : ι) : ℝ :=
  D.ρ i ^ (L - k) * (D.ρ j ^ k * D.c i j)

omit [DecidableEq ι] in
theorem pairWeight_nonneg (L k : ℕ) (i j : ι) :
    0 ≤ pairWeight D L k i j :=
  mul_nonneg (D.pow_nonneg' i _) (mul_nonneg (D.pow_nonneg' j _) (D.c_nonneg i j))

theorem summable_pairWeight_row (L k : ℕ) (i : ι) :
    Summable (pairWeight D L k i) := (D.summable_row_pow k i).mul_left _

omit [DecidableEq ι] in
private theorem tsum_pairWeight_row (L k : ℕ) (i : ι) :
    ∑' j, pairWeight D L k i j = D.ρ i ^ (L - k) * D.inner k i := by
  exact tsum_mul_left

theorem summable_pairWeight_outer {L k : ℕ} (hL : 2 ≤ L - k) :
    Summable (fun i => ∑' j, pairWeight D L k i j) := by
  simp only [tsum_pairWeight_row]
  apply ((D.summable_pow hL).mul_right D.B).of_nonneg_of_le
  · exact fun i => mul_nonneg (D.pow_nonneg' i _) (D.inner_nonneg k i)
  · exact fun i => mul_le_mul_of_nonneg_left (D.inner_le k i) (D.pow_nonneg' i _)

/-- The reference-separation weight of the strictly positive transitions
whose eigenvalue ratio exceeds the gap factor. -/
def transitionWeight (L k : ℕ) (i j : ι) : ℝ :=
  if D.q * D.ρ i < D.ρ j ∧ D.ρ j < D.ρ i then pairWeight D L k i j else 0

/-- The normalized marked thermal remainder at the reference separation. -/
def transitionWindow (L k : ℕ) (Z : ℝ) : ℝ :=
  (∑' i, ∑' j, transitionWeight D L k i j) / Z

omit [DecidableEq ι] in
private theorem transitionWeight_nonneg (L k : ℕ) (i j : ι) :
    0 ≤ transitionWeight D L k i j := by
  unfold transitionWeight
  split_ifs
  · exact pairWeight_nonneg D L k i j
  · exact le_rfl

omit [DecidableEq ι] in
private theorem transitionWeight_le (L k : ℕ) (i j : ι) :
    transitionWeight D L k i j ≤ pairWeight D L k i j := by
  unfold transitionWeight
  split_ifs
  · exact le_rfl
  · exact pairWeight_nonneg D L k i j

private theorem summable_transitionWeight_row (L k : ℕ) (i : ι) :
    Summable (transitionWeight D L k i) :=
  (summable_pairWeight_row D L k i).of_nonneg_of_le
    (transitionWeight_nonneg D L k i) (transitionWeight_le D L k i)

private theorem summable_transitionWeight_outer {L k : ℕ} (hL : 2 ≤ L - k) :
    Summable (fun i => ∑' j, transitionWeight D L k i j) :=
  (summable_pairWeight_outer D hL).of_nonneg_of_le
    (fun i => tsum_nonneg (transitionWeight_nonneg D L k i))
    (fun i => (summable_transitionWeight_row D L k i).tsum_le_tsum
      (transitionWeight_le D L k i) (summable_pairWeight_row D L k i))

/-- A transition in the marked window has excited states at both ends. -/
theorem transitionWindow_excited {i j : ι}
    (hlo : D.q * D.ρ i < D.ρ j) (hhi : D.ρ j < D.ρ i) :
    i ≠ D.i₀ ∧ j ≠ D.i₀ := by
  have hj : j ≠ D.i₀ := by
    intro h
    rw [h, D.ρ_i₀] at hhi
    exact (not_lt_of_ge (D.ρ_le_one i)) hhi
  refine ⟨fun hi => ?_, hj⟩
  rw [hi, D.ρ_i₀, mul_one] at hlo
  exact (not_lt_of_ge (D.gap j hj)) hlo

private theorem transitionWeight_le_excited (L k : ℕ) (i j : ι) :
    transitionWeight D L k i j ≤
      D.ρ i ^ (L - k) * (if i = D.i₀ ∨ j = D.i₀ then 0 else D.ρ j ^ k * D.c i j) := by
  unfold transitionWeight
  split_ifs with h h₀
  · obtain ⟨hi, hj⟩ := transitionWindow_excited D h.1 h.2
    exact (h₀.elim hi hj).elim
  · exact le_rfl
  · simp
  · exact pairWeight_nonneg D L k i j

private theorem summable_bss_row (k : ℕ) (i : ι) :
    Summable (fun j => if i = D.i₀ ∨ j = D.i₀ then 0 else D.ρ j ^ k * D.c i j) := by
  by_cases hi : i = D.i₀
  · simp [hi]
  · simpa only [hi, false_or] using D.summable_ite
      (fun j => mul_nonneg (D.pow_nonneg' j _) (D.c_nonneg i j)) (D.summable_row_pow k i)

private theorem summable_bss_outer {L k : ℕ} (hL : 2 ≤ L - k) :
    Summable (fun i => if i = D.i₀ then 0 else D.ρ i ^ (L - k) * D.exRow k i) := by
  apply D.summable_ite (fun i => mul_nonneg (D.pow_nonneg' i _) (D.exRow_nonneg k i))
  exact ((D.summable_pow hL).mul_right D.B).of_nonneg_of_le
    (fun i => mul_nonneg (D.pow_nonneg' i _) (D.exRow_nonneg k i))
    (fun i => mul_le_mul_of_nonneg_left (D.exRow_le k i) (D.pow_nonneg' i _))

/-- The new remainder is bounded by the corresponding excited-excited block,
with the same reference separation and physical normalization. -/
theorem transitionWindow_le_excitedBlock {L k : ℕ} (hL : 2 ≤ L - k) {Z : ℝ} (hZ : 0 ≤ Z) :
    transitionWindow D L k Z ≤ D.bss (L - k) k / Z := by
  have hrow (i : ι) :
      (∑' j, transitionWeight D L k i j) ≤
        (if i = D.i₀ then 0 else D.ρ i ^ (L - k) * D.exRow k i) := by
    have h := (summable_transitionWeight_row D L k i).tsum_le_tsum
      (transitionWeight_le_excited D L k i) ((summable_bss_row D k i).mul_left _)
    rw [tsum_mul_left] at h
    by_cases hi : i = D.i₀
    · simpa [hi] using h
    · simpa [hi, SpectralPairData.exRow] using h
  exact div_le_div_of_nonneg_right
    ((summable_transitionWeight_outer D hL).tsum_le_tsum hrow (summable_bss_outer D hL)) hZ

omit [DecidableEq ι] in
theorem pairWeight_shift {L k a : ℕ} (ha : a ≤ k) (hk : k ≤ L) {i j : ι}
    (hi : D.ρ i ≠ 0) :
    pairWeight D L k i j = pairWeight D L a i j * (D.ρ j / D.ρ i) ^ (k - a) := by
  have hL : L - a = L - k + (k - a) := by omega
  have hk' : k = a + (k - a) := by omega
  unfold pairWeight
  rw [hL, pow_add, div_pow]
  nth_rw 2 [hk']
  rw [pow_add]
  field_simp

/-- The signed four-offset excess of a single marked transition. The
complementary leg shrinks as the forward leg grows. -/
def fourOffsetPairExcess (L d s : ℕ) (q : ℝ) (i j : ι) : ℝ :=
  (pairWeight D L (d + 2 * s) i j - pairWeight D L (d + 3 * s) i j) -
    q ^ (2 * s) * (pairWeight D L d i j - pairWeight D L (d + s) i j)

omit [DecidableEq ι] in
theorem fourOffsetPairExcess_eq {L d s : ℕ} (hfit : d + 3 * s + 2 ≤ L)
    (q : ℝ) {i j : ι} (hi : D.ρ i ≠ 0) :
    fourOffsetPairExcess D L d s q i j =
      pairWeight D L d i j *
        ((D.ρ j / D.ρ i) ^ (2 * s) - q ^ (2 * s)) * (1 - (D.ρ j / D.ρ i) ^ s) := by
  unfold fourOffsetPairExcess
  rw [pairWeight_shift D (a := d) (k := d + 2 * s) (by omega) (by omega) hi,
    pairWeight_shift D (a := d) (k := d + 3 * s) (by omega) (by omega) hi,
    pairWeight_shift D (a := d) (k := d + s) (by omega) (by omega) hi]
  simp only [Nat.add_sub_cancel_left]
  rw [show 3 * s = 2 * s + s by omega, pow_add]
  ring

omit [DecidableEq ι] in
/-- Exactly diagonal and backward transitions, as well as sufficiently
energetic forward transitions, cannot contribute a positive excess.
The threshold is independent of the cap carried by the spectral data. -/
theorem fourOffsetPairExcess_nonpos_of_off_window {L d s : ℕ}
    (hfit : d + 3 * s + 2 ≤ L) {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) {i j : ι}
    (hout : ¬ (q * D.ρ i < D.ρ j ∧ D.ρ j < D.ρ i)) :
    fourOffsetPairExcess D L d s q i j ≤ 0 := by
  by_cases hi : D.ρ i = 0
  · unfold fourOffsetPairExcess pairWeight
    have h₀ : L - d ≠ 0 := by omega
    have h₁ : L - (d + s) ≠ 0 := by omega
    have h₂ : L - (d + 2 * s) ≠ 0 := by omega
    have h₃ : L - (d + 3 * s) ≠ 0 := by omega
    simp [hi, h₀, h₁, h₂, h₃]
  have hip : 0 < D.ρ i := lt_of_le_of_ne (D.ρ_nonneg i) (Ne.symm hi)
  let r := D.ρ j / D.ρ i
  have hr : 0 ≤ r := div_nonneg (D.ρ_nonneg j) hip.le
  rw [fourOffsetPairExcess_eq D hfit q hi]
  change pairWeight D L d i j * (r ^ (2 * s) - q ^ (2 * s)) * (1 - r ^ s) ≤ 0
  by_cases hback : 1 ≤ r
  · exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (pairWeight_nonneg D L d i j)
        (sub_nonneg.mpr (pow_le_pow_left₀ hq (hq₁.trans hback) _)))
      (sub_nonpos.mpr (one_le_pow₀ hback))
  · have hrlt : r < 1 := lt_of_not_ge hback
    have hji : D.ρ j < D.ρ i := by simpa [r] using (div_lt_iff₀ hip).mp hrlt
    have hhard : r ≤ q := (div_le_iff₀ hip).mpr (le_of_not_gt (fun hh => hout ⟨hh, hji⟩))
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (pairWeight_nonneg D L d i j)
        (sub_nonpos.mpr (pow_le_pow_left₀ hr hhard _)))
      (sub_nonneg.mpr (pow_le_one₀ hr hrlt.le))

#print axioms fourOffsetPairExcess_eq
#print axioms fourOffsetPairExcess_nonpos_of_off_window

/-- The positive excess on the soft forward transition window, including
the vacuum launch. Its sum uses the original period and partition. -/
def fourOffsetWindow (L d s : ℕ) (Z q : ℝ) : ℝ :=
  (∑' i, ∑' j, max 0 (fourOffsetPairExcess D L d s q i j)) / Z

omit [DecidableEq ι] in
private theorem fourOffsetPositive_le_pairWeight {L d s : ℕ}
    (hfit : d + 3 * s + 2 ≤ L) {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) (i j : ι) :
    max 0 (fourOffsetPairExcess D L d s q i j) ≤ pairWeight D L d i j := by
  apply max_le (pairWeight_nonneg D L d i j)
  by_cases hin : q * D.ρ i < D.ρ j ∧ D.ρ j < D.ρ i
  · have hip := (D.ρ_nonneg j).trans_lt hin.2
    rw [fourOffsetPairExcess_eq D hfit q hip.ne']
    let r := D.ρ j / D.ρ i
    have hr : 0 ≤ r := div_nonneg (D.ρ_nonneg j) hip.le
    have hr₁ : r ≤ 1 := (div_le_iff₀ hip).mpr (by simpa using hin.2.le)
    have hqr : q ≤ r := (le_div_iff₀ hip).mpr hin.1.le
    change pairWeight D L d i j * (r ^ (2 * s) - q ^ (2 * s)) * (1 - r ^ s) ≤
      pairWeight D L d i j
    have hmul : 0 ≤ pairWeight D L d i j * (r ^ (2 * s) - q ^ (2 * s)) :=
      mul_nonneg (pairWeight_nonneg D L d i j)
        (sub_nonneg.mpr (pow_le_pow_left₀ hq hqr _))
    exact (mul_le_of_le_one_right hmul (sub_le_self _ (pow_nonneg hr _))).trans
      (mul_le_of_le_one_right (pairWeight_nonneg D L d i j)
        ((sub_le_self _ (pow_nonneg hq _)).trans (pow_le_one₀ hr hr₁)))
  · exact (fourOffsetPairExcess_nonpos_of_off_window D hfit hq hq₁ hin).trans
      (pairWeight_nonneg D L d i j)

/-- Countable real/tsum port of `fourOffsetWindowOn_le_bssOn`, by 0x90.
Source: `0x90/yangs-mills-proof` at `ca48d18983cff45220cc6b16ebd7533de653e5a3`,
`continuum-gap/lean/FourMarkSmoothedElimination.lean`. An excited state reached from the vacuum
may exceed the cutoff only if its marked coefficient vanishes. A vacuum
arrival has nonpositive signed excess from the unit spectral cap. -/
theorem fourOffsetWindow_le_bss_of_vacuum_cut {L d₀ d s : ℕ}
    (hd₀ : d₀ ≤ d) (hfit : d + 3 * s + 2 ≤ L) {Z q : ℝ}
    (hZ : 0 ≤ Z) (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (hlaunch : ∀ j, D.c D.i₀ j = 0 ∨ D.ρ j ≤ q ∨ j = D.i₀) :
    fourOffsetWindow D L d s Z q ≤ D.bss (L - d₀) d₀ / Z := by
  let E i j := max 0 (fourOffsetPairExcess D L d s q i j)
  let W i j := if i = D.i₀ ∨ j = D.i₀ then 0 else pairWeight D L d₀ i j
  have hE₀ (i j : ι) : 0 ≤ E i j := le_max_left _ _
  have hW₀ (i j : ι) : 0 ≤ W i j := by
    dsimp [W]
    split_ifs
    · exact le_rfl
    · exact pairWeight_nonneg D L d₀ i j
  have hErow (i : ι) : Summable (E i) :=
    (summable_pairWeight_row D L d i).of_nonneg_of_le (hE₀ i)
      (fourOffsetPositive_le_pairWeight D hfit hq hq₁ i)
  have hEouter : Summable (fun i => ∑' j, E i j) :=
    (summable_pairWeight_outer D (by omega : 2 ≤ L - d)).of_nonneg_of_le
      (fun i => tsum_nonneg (hE₀ i))
      (fun i => (hErow i).tsum_le_tsum (fourOffsetPositive_le_pairWeight D hfit hq hq₁ i)
        (summable_pairWeight_row D L d i))
  have hWle (i j : ι) : W i j ≤ pairWeight D L d₀ i j := by
    dsimp [W]
    split_ifs
    · exact pairWeight_nonneg D L d₀ i j
    · exact le_rfl
  have hWrow (i : ι) : Summable (W i) :=
    (summable_pairWeight_row D L d₀ i).of_nonneg_of_le (hW₀ i) (hWle i)
  have hWouter : Summable (fun i => ∑' j, W i j) :=
    (summable_pairWeight_outer D (by omega : 2 ≤ L - d₀)).of_nonneg_of_le
      (fun i => tsum_nonneg (hW₀ i))
      (fun i => (hWrow i).tsum_le_tsum (hWle i) (summable_pairWeight_row D L d₀ i))
  have hdom (i j : ι) : E i j ≤ W i j := by
    by_cases hoff : ¬ (q * D.ρ i < D.ρ j ∧ D.ρ j < D.ρ i)
    · exact (max_eq_left (fourOffsetPairExcess_nonpos_of_off_window D hfit hq hq₁ hoff)).le.trans
        (hW₀ i j)
    have hin := not_not.mp hoff
    by_cases hi : i = D.i₀
    · subst i
      rcases hlaunch j with hz | hcut | hj
      · simp [E, W, fourOffsetPairExcess, pairWeight, hz]
      · rw [D.ρ_i₀, mul_one] at hin
        exact (hcut.not_gt hin.1).elim
      · exact (hin.2.ne (congrArg D.ρ hj)).elim
    have hj : j ≠ D.i₀ := by
      intro hj
      rw [hj, D.ρ_i₀] at hin
      exact (D.ρ_le_one i).not_gt hin.2
    have hip := (D.ρ_nonneg j).trans_lt hin.2
    have hr : D.ρ j / D.ρ i ≤ 1 := (div_le_one hip).mpr hin.2.le
    have hc := pow_le_one₀ (div_nonneg (D.ρ_nonneg j) hip.le) hr (n := d - d₀)
    calc E i j ≤ pairWeight D L d i j := fourOffsetPositive_le_pairWeight D hfit hq hq₁ i j
      _ ≤ pairWeight D L d₀ i j := by
        rw [pairWeight_shift D hd₀ (by omega) hip.ne']
        exact mul_le_of_le_one_right (pairWeight_nonneg D L d₀ i j) hc
      _ = W i j := by simp [W, hi, hj]
  have hsum (i : ι) : (∑' j, W i j) =
      if i = D.i₀ then 0 else D.ρ i ^ (L - d₀) * D.exRow d₀ i := by
    by_cases hi : i = D.i₀
    · simp [W, hi]
    · rw [if_neg hi, SpectralPairData.exRow, ← tsum_mul_left]
      apply tsum_congr
      intro j
      by_cases hj : j = D.i₀ <;> simp [W, hi, hj, pairWeight]
  unfold fourOffsetWindow SpectralPairData.bss
  apply div_le_div_of_nonneg_right _ hZ
  rw [← tsum_congr hsum]
  exact hEouter.tsum_le_tsum (fun i => (hErow i).tsum_le_tsum (hdom i) (hWrow i)) hWouter

#print axioms fourOffsetWindow_le_bss_of_vacuum_cut

/-- If the proposed cutoff lies below the absolute transfer gap, no
vacuum incoming pair has positive signed excess. The entire error is
bounded by the incoming excited trace, with the original normalization
and the squared cap of the marked slab operator. -/
theorem fourOffsetWindow_le_excitedTrace_of_gap {L d s : ℕ}
    (hfit : d + 3 * s + 2 ≤ L) {Z q : ℝ} (hZ : 0 ≤ Z)
    (hγ : D.q ≤ q) (hq₁ : q ≤ 1) :
    fourOffsetWindow D L d s Z q ≤ D.B * D.exc (L - d) / Z := by
  let W := pairWeight D L d
  let E i j := max 0 (fourOffsetPairExcess D L d s q i j)
  let A i := if i = D.i₀ then 0 else D.ρ i ^ (L - d)
  have hq := D.q_nonneg.trans hγ
  have hE₀ (i j : ι) : 0 ≤ E i j := le_max_left _ _
  have hEW (i j : ι) : E i j ≤ W i j := fourOffsetPositive_le_pairWeight D hfit hq hq₁ i j
  have hRow (i : ι) : Summable (E i) :=
    (summable_pairWeight_row D L d i).of_nonneg_of_le (hE₀ i) (hEW i)
  have hOuter : Summable (fun i => ∑' j, E i j) :=
    (summable_pairWeight_outer D (by omega : 2 ≤ L - d)).of_nonneg_of_le
      (fun i => tsum_nonneg (hE₀ i))
      (fun i => (hRow i).tsum_le_tsum (hEW i) (summable_pairWeight_row D L d i))
  have hrowBound (i : ι) : (∑' j, E i j) ≤ D.B * A i := by
    by_cases hi : i = D.i₀
    · subst i
      have hvac (j : ι) : E D.i₀ j = 0 := by
        apply max_eq_left
        apply fourOffsetPairExcess_nonpos_of_off_window D hfit hq hq₁
        by_cases hj : j = D.i₀
        · simp [hj]
        · rw [D.ρ_i₀, mul_one]
          exact fun h => (not_lt_of_ge ((D.gap j hj).trans hγ)) h.1
      simp [hvac, A]
    · have h := (hRow i).tsum_le_tsum (hEW i) (summable_pairWeight_row D L d i)
      rw [show (∑' j, W i j) = D.ρ i ^ (L - d) * D.inner d i by
        exact tsum_pairWeight_row D L d i] at h
      simpa only [A, if_neg hi, mul_comm D.B] using
        h.trans (mul_le_mul_of_nonneg_left (D.inner_le d i) (D.pow_nonneg' i _))
  have hA : Summable A := D.summable_ite (fun i => D.pow_nonneg' i _)
      (D.summable_pow (by omega : 2 ≤ L - d))
  unfold fourOffsetWindow
  apply div_le_div_of_nonneg_right _ hZ
  change (∑' i, ∑' j, E i j) ≤ D.B * ∑' i, A i
  rw [← tsum_mul_left]
  exact hOuter.tsum_le_tsum hrowBound (hA.mul_left _)

#print axioms fourOffsetWindow_le_excitedTrace_of_gap

theorem ratio_fourOffset_le_window {L d s : ℕ} (hfit : d + 3 * s + 2 ≤ L)
    {Z q : ℝ} (hZ : 0 < Z) (hq : 0 ≤ q) (hq₁ : q ≤ 1) :
    (D.ratio L Z (d + 2 * s) - D.ratio L Z (d + 3 * s)) -
      q ^ (2 * s) * (D.ratio L Z d - D.ratio L Z (d + s)) ≤
        fourOffsetWindow D L d s Z q := by
  let row (k : ℕ) (i : ι) := ∑' j, pairWeight D L k i j
  have hrow (k : ℕ) (i : ι) := summable_pairWeight_row D L k i
  have houter (k : ℕ) (hk : 2 ≤ L - k) : Summable (row k) :=
    summable_pairWeight_outer D hk
  have hp (i : ι) : Summable (fun j => max 0 (fourOffsetPairExcess D L d s q i j)) :=
    (hrow d i).of_nonneg_of_le (fun _ => le_max_left _ _)
      (fourOffsetPositive_le_pairWeight D hfit hq hq₁ i)
  have hb (i : ι) :
      (row (d + 2 * s) i - row (d + 3 * s) i) -
        q ^ (2 * s) * (row d i - row (d + s) i) ≤
          ∑' j, max 0 (fourOffsetPairExcess D L d s q i j) := by
    have hs₀ := (hrow d i).sub (hrow (d + s) i)
    have hs₂ := (hrow (d + 2 * s) i).sub (hrow (d + 3 * s) i)
    have hh := (hs₂.sub (hs₀.mul_left (q ^ (2 * s)))).tsum_le_tsum
      (fun j => le_max_right 0 (fourOffsetPairExcess D L d s q i j)) (hp i)
    simp only [fourOffsetPairExcess] at hh
    rw [Summable.tsum_sub hs₂ (hs₀.mul_left _), tsum_mul_left,
      Summable.tsum_sub (hrow d i) (hrow (d + s) i),
      Summable.tsum_sub (hrow (d + 2 * s) i) (hrow (d + 3 * s) i)] at hh
    exact hh
  have hpOuter : Summable (fun i => ∑' j, max 0 (fourOffsetPairExcess D L d s q i j)) :=
    (houter d (by omega)).of_nonneg_of_le
      (fun _ => tsum_nonneg (fun _ => le_max_left _ _))
      (fun i => (hp i).tsum_le_tsum (fourOffsetPositive_le_pairWeight D hfit hq hq₁ i) (hrow d i))
  have ho₀ := (houter d (by omega)).sub (houter (d + s) (by omega))
  have ho₂ := (houter (d + 2 * s) (by omega)).sub (houter (d + 3 * s) (by omega))
  have hs := (ho₂.sub (ho₀.mul_left (q ^ (2 * s)))).tsum_le_tsum hb hpOuter
  rw [Summable.tsum_sub ho₂ (ho₀.mul_left _), tsum_mul_left,
    Summable.tsum_sub (houter d (by omega)) (houter (d + s) (by omega)),
    Summable.tsum_sub (houter (d + 2 * s) (by omega)) (houter (d + 3 * s) (by omega))] at hs
  dsimp only [row] at hs
  simp only [tsum_pairWeight_row] at hs
  simpa only [SpectralPairData.ratio, SpectralPairData.numer, fourOffsetWindow, sub_div, mul_div_assoc]
    using div_le_div_of_nonneg_right hs hZ.le

#print axioms ratio_fourOffset_le_window

/-- A pointwise centered Gram budget for the positive four-offset window.
The center may be any value strictly below the proposed stride multiplier. -/
private theorem fourOffset_pos_le_centered_square {x τ c : ℝ}
    (hx : 0 ≤ x) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hc : c < τ) :
    max 0 ((x^2 - τ^2) * (1 - x)) ≤
      ((1 - τ^2) / (4 * (τ - c))) * (x - c)^2 := by
  have hden : 0 < 4 * (τ - c) := mul_pos (by norm_num) (sub_pos.mpr hc)
  have hnum : 0 ≤ 1 - τ^2 := sub_nonneg.mpr (pow_le_one₀ hτ hτ₁)
  apply max_le (mul_nonneg (div_nonneg hnum hden.le) (sq_nonneg _))
  by_cases htop : 1 ≤ x
  · have hleft : 0 ≤ x^2 - τ^2 :=
      sub_nonneg.mpr (pow_le_pow_left₀ hτ (hτ₁.trans htop) _)
    exact (mul_nonpos_of_nonneg_of_nonpos hleft (sub_nonpos.mpr htop)).trans
      (mul_nonneg (div_nonneg hnum hden.le) (sq_nonneg _))
  · have hx₁ : x ≤ 1 := (lt_of_not_ge htop).le
    by_cases hlo : x ≤ τ
    · have hleft : x^2 - τ^2 ≤ 0 :=
        sub_nonpos.mpr (pow_le_pow_left₀ hx hlo _)
      exact (mul_nonpos_of_nonpos_of_nonneg hleft (sub_nonneg.mpr hx₁)).trans
        (mul_nonneg (div_nonneg hnum hden.le) (sq_nonneg _))
    · have hτx : τ ≤ x := (lt_of_not_ge hlo).le
      have hcap : (x + τ) * (1 - x) ≤ 1 - τ^2 := by
        calc
          (x + τ) * (1 - x) ≤ (1 + τ) * (1 - τ) :=
            mul_le_mul (add_le_add_left hx₁ _) (sub_le_sub_left hτx _)
              (sub_nonneg.mpr hx₁) (by positivity)
          _ = _ := by ring
      have hsquare : x - τ ≤ (x - c)^2 / (4 * (τ - c)) :=
        (le_div_iff₀ hden).2 (by nlinarith [sq_nonneg (x - 2 * τ + c)])
      calc
        (x^2 - τ^2) * (1 - x) = (x - τ) * ((x + τ) * (1 - x)) := by ring
        _ ≤ (x - τ) * (1 - τ^2) := mul_le_mul_of_nonneg_left hcap (sub_nonneg.mpr hτx)
        _ ≤ ((x - c)^2 / (4 * (τ - c))) * (1 - τ^2) :=
          mul_le_mul_of_nonneg_right hsquare hnum
        _ = _ := by ring

private theorem fourOffsetWindow_le_quadratic_ratio {L d s : ℕ}
    (hfit : d + 3 * s + 2 ≤ L) {Z q c K extra : ℝ}
    (hZ : 0 < Z) (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (hMajorant : ∀ x : ℝ, 0 ≤ x →
      max 0 ((x^2 - (q^s)^2) * (1 - x)) ≤ K * ((x - c)^2 + extra)) :
    fourOffsetWindow D L d s Z q ≤
      K * (D.ratio L Z (d + 2*s) - 2*c * D.ratio L Z (d+s) +
        (c^2 + extra) * D.ratio L Z d) := by
  let E (i j : ι) := max 0 (fourOffsetPairExcess D L d s q i j)
  let C (i j : ι) := pairWeight D L (d+2*s) i j -
    2*c * pairWeight D L (d+s) i j + (c^2 + extra) * pairWeight D L d i j
  have hpoint (i j : ι) : E i j ≤ K * C i j := by
    by_cases hi : D.ρ i = 0
    · have hz (k : ℕ) (hk : L-k ≠ 0) : pairWeight D L k i j = 0 := by
        simp [pairWeight, hi, zero_pow hk]
      simp [E, fourOffsetPairExcess, C, hz d (by omega), hz (d+s) (by omega),
        hz (d+2*s) (by omega), hz (d+3*s) (by omega)]
    have h₁ := pairWeight_shift D (L := L) (a := d) (k := d+s) (by omega) (by omega) (j := j) hi
    have h₂ := pairWeight_shift D (L := L) (a := d) (k := d+2*s) (by omega) (by omega) (j := j) hi
    have hW := pairWeight_nonneg D L d i j
    have hn := pow_nonneg (div_nonneg (D.ρ_nonneg j) (D.ρ_nonneg i)) s
    have hh := hMajorant _ hn
    dsimp only [E, C]
    rw [fourOffsetPairExcess_eq D hfit q hi, h₁, h₂]
    simp only [Nat.add_sub_cancel_left, show 2*s = s*2 by omega, pow_mul]
    rw [mul_assoc]
    have hmax := mul_max_of_nonneg (0 : ℝ)
      (((((D.ρ j / D.ρ i)^s)^2) - (q^s)^2) * (1 - (D.ρ j / D.ρ i)^s)) hW
    rw [mul_zero] at hmax
    rw [← hmax]
    calc
      _ ≤ pairWeight D L d i j *
          (K * ((((D.ρ j / D.ρ i)^s) - c)^2 + extra)) :=
        mul_le_mul_of_nonneg_left hh hW
      _ = _ := by ring
  let row (k : ℕ) (i : ι) := ∑' j, pairWeight D L k i j
  let A (i : ι) := row (d+2*s) i - 2*c * row (d+s) i + (c^2 + extra) * row d i
  have hrow (k : ℕ) (i : ι) := summable_pairWeight_row D L k i
  have hC (i : ι) : Summable (C i) :=
    ((hrow (d+2*s) i).sub ((hrow (d+s) i).mul_left (2*c))).add ((hrow d i).mul_left (c^2 + extra))
  have hCrow (i : ι) : (∑' j, C i j) = A i := by
    dsimp only [C, A, row]
    rw [Summable.tsum_add
          ((hrow (d+2*s) i).sub ((hrow (d+s) i).mul_left (2*c)))
          ((hrow d i).mul_left (c^2 + extra)),
        Summable.tsum_sub (hrow (d+2*s) i) ((hrow (d+s) i).mul_left (2*c)),
        tsum_mul_left, tsum_mul_left]
  have hE (i : ι) : Summable (E i) :=
    (hrow d i).of_nonneg_of_le (fun _ => le_max_left _ _)
      (fourOffsetPositive_le_pairWeight D hfit hq hq₁ i)
  have hcmp (i : ι) : (∑' j, E i j) ≤ K * A i := by
    have h := (hE i).tsum_le_tsum (hpoint i) ((hC i).mul_left K)
    rwa [tsum_mul_left, hCrow] at h
  have hout (k : ℕ) (hk : 2 ≤ L-k) : Summable (row k) := summable_pairWeight_outer D hk
  have hA : Summable A :=
    ((hout (d+2*s) (by omega)).sub ((hout (d+s) (by omega)).mul_left (2*c))).add
      ((hout d (by omega)).mul_left (c^2 + extra))
  have hEout : Summable (fun i => ∑' j, E i j) :=
    (hout d (by omega)).of_nonneg_of_le (fun i => tsum_nonneg fun _ => le_max_left _ _)
      (fun i => (hE i).tsum_le_tsum (fourOffsetPositive_le_pairWeight D hfit hq hq₁ i) (hrow d i))
  have h := hEout.tsum_le_tsum hcmp (hA.mul_left K)
  rw [tsum_mul_left] at h
  have hAtotal : (∑' i, A i) =
      (∑' i, row (d+2*s) i) - 2*c*(∑' i, row (d+s) i) + (c^2 + extra)*(∑' i, row d i) := by
    dsimp only [A]
    rw [Summable.tsum_add
          ((hout (d+2*s) (by omega)).sub ((hout (d+s) (by omega)).mul_left (2*c)))
          ((hout d (by omega)).mul_left (c^2 + extra)),
        Summable.tsum_sub (hout (d+2*s) (by omega)) ((hout (d+s) (by omega)).mul_left (2*c)),
        tsum_mul_left, tsum_mul_left]
  rw [hAtotal] at h
  dsimp only [E, row] at h
  simp only [tsum_pairWeight_row] at h
  simpa only [SpectralPairData.ratio, SpectralPairData.numer, fourOffsetWindow,
    add_div, sub_div, mul_div_assoc] using div_le_div_of_nonneg_right h hZ.le

/-- The pointwise square majorant summed at the original two-leg cylinder
weights. No clipping correction is used in the three moments on the right. -/
theorem fourOffsetWindow_le_centered_ratio {L d s : ℕ} (hfit : d + 3 * s + 2 ≤ L)
    {Z q c : ℝ} (hZ : 0 < Z) (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hc : c < q^s) :
    fourOffsetWindow D L d s Z q ≤
      ((1 - (q^s)^2) / (4 * (q^s - c))) *
        (D.ratio L Z (d + 2*s) - 2*c * D.ratio L Z (d+s) + c^2 * D.ratio L Z d) := by
  simpa only [add_zero] using fourOffsetWindow_le_quadratic_ratio D hfit
    (c := c) (extra := 0) hZ hq hq₁
    (fun x hx => by simpa only [add_zero] using
      fourOffset_pos_le_centered_square hx (pow_nonneg hq s) (pow_le_one₀ hq hq₁) hc)

/-- Where the sharp shifted quadratic envelope touches the positive window.
The parameter `κ` is the penalty on the squared displacement from unit survival. -/
private def fourOffsetSlackContact (τ κ : ℝ) : ℝ :=
  (κ + 2 - Real.sqrt ((κ + 2)^2 - 3 * (1 - τ^2))) / 3

/-- The least uniform additive slack when the coefficient of the
unit-centered square is fixed to `κ`. -/
def fourOffsetSharpSlack (τ κ : ℝ) : ℝ :=
  let u := fourOffsetSlackContact τ κ
  u^2 * (κ + 2 - 2*u)

private theorem fourOffsetSlackContact_spec {τ κ : ℝ}
    (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hκ : 0 ≤ κ) :
    let u := fourOffsetSlackContact τ κ
    0 ≤ u ∧ 2*u ≤ 1-τ ∧ 1-τ^2 = 2*(κ+2)*u-3*u^2 := by
  let b := κ+2
  let Δ := b^2 - 3*(1-τ^2)
  let v := Real.sqrt Δ
  let u := (b-v)/3
  have hΔ : 0 ≤ Δ := by dsimp [Δ, b]; nlinarith [sq_nonneg κ, sq_nonneg τ]
  have hv : v^2 = Δ := Real.sq_sqrt hΔ
  have hb : 0 < b := by dsimp [b]; positivity
  have hv₀ : 0 ≤ v := Real.sqrt_nonneg Δ
  have hv_le : v ≤ b := (Real.sqrt_le_iff.mpr ⟨hb.le, by
    dsimp [Δ]; nlinarith [pow_le_one₀ hτ hτ₁ (n := 2)]⟩)
  have hτv : 2*τ ≤ v := (Real.le_sqrt (by positivity) hΔ).mpr (by
    dsimp [Δ, b]; nlinarith [sq_nonneg κ, pow_le_one₀ hτ hτ₁ (n := 2)])
  have hu : u * (b+v) = 1-τ^2 := by
    dsimp only [u]
    dsimp only [Δ] at hv
    nlinarith
  have hupper : 2*u ≤ 1-τ := by
    apply (mul_le_mul_iff_of_pos_right (add_pos_of_pos_of_nonneg hb hv₀)).mp
    have hsum : 2*(1+τ) ≤ b+v := by dsimp [b]; linarith
    have hh := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hτ₁)
    nlinarith only [hh, hu]
  have hroot : 1-τ^2 = 2*b*u-3*u^2 := by
    dsimp only [u]
    dsimp only [Δ] at hv
    nlinarith
  exact ⟨div_nonneg (sub_nonneg.mpr hv_le) (by norm_num), hupper, hroot⟩

/-- Sharp on all nonnegative survival ratios, including ratios above one.
The contact lies in the forward window and attains the bound. -/
theorem fourOffsetSharpSlack_isLeast {τ κ : ℝ}
    (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hκ : 0 ≤ κ) :
    IsLeast {A : ℝ | ∀ x : ℝ, 0 ≤ x →
      max 0 ((x^2-τ^2)*(1-x)) ≤ A + κ*(1-x)^2} (fourOffsetSharpSlack τ κ) := by
  let u := fourOffsetSlackContact τ κ
  obtain ⟨hu, hu₁, hroot⟩ := fourOffsetSlackContact_spec hτ hτ₁ hκ
  change 0 ≤ u at hu
  change 2*u ≤ 1-τ at hu₁
  change 1-τ^2 = 2*(κ+2)*u-3*u^2 at hroot
  have hslack : 0 ≤ fourOffsetSharpSlack τ κ := by
    change 0 ≤ u^2 * (κ+2-2*u)
    exact mul_nonneg (sq_nonneg _) (by linarith)
  have hfactor (x : ℝ) :
      fourOffsetSharpSlack τ κ + κ*(1-x)^2 - (x^2-τ^2)*(1-x) =
        ((1-x)-u)^2 * (κ+2-2*u-(1-x)) := by
    have hmul := congrArg (fun z : ℝ => z*(1-x)) hroot
    change u^2*(κ+2-2*u) + κ*(1-x)^2 - (x^2-τ^2)*(1-x) = _
    nlinarith only [hmul]
  constructor
  · intro x hx
    have hbudget := add_nonneg hslack (mul_nonneg hκ (sq_nonneg (1-x)))
    refine max_le hbudget ?_
    by_cases htop : 1 ≤ x
    · have hp : 0 ≤ x^2-τ^2 :=
        sub_nonneg.mpr (pow_le_pow_left₀ hτ (hτ₁.trans htop) _)
      exact (mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr htop)).trans hbudget
    · have hx₁ := (lt_of_not_ge htop).le
      by_cases hlow : x ≤ τ
      · have hp : x^2-τ^2 ≤ 0 :=
          sub_nonpos.mpr (pow_le_pow_left₀ hx hlow _)
        exact (mul_nonpos_of_nonpos_of_nonneg hp (sub_nonneg.mpr hx₁)).trans hbudget
      · have hf : 0 ≤ ((1-x)-u)^2 * (κ+2-2*u-(1-x)) :=
          mul_nonneg (sq_nonneg _) (by linarith [lt_of_not_ge hlow])
        rw [← hfactor] at hf
        exact sub_nonneg.mp hf
  · intro A hA
    have hh := hA (1-u) (by linarith : 0 ≤ 1-u)
    have hc : 0 ≤ ((1-u)^2-τ^2)*(1-(1-u)) := by
      have hτu : τ ≤ 1-u := by linarith
      exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hτ hτu _)) (by linarith)
    rw [max_eq_right hc] at hh
    have he := hfactor (1-u)
    rw [show 1-(1-u)-u=0 by ring, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] at he
    linarith only [he, hh]

/-- A closed-form upper envelope for the optimal slack. For positive
`κ` this improves the usual Young slack with denominator `4*κ`. -/
theorem fourOffsetSharpSlack_le_simple_bound {τ κ : ℝ}
    (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hκ : 0 ≤ κ) :
    fourOffsetSharpSlack τ κ ≤ (1-τ^2)^2 / (4*(κ+1+τ)) := by
  apply (fourOffsetSharpSlack_isLeast hτ hτ₁ hκ).2
  intro x hx
  let b := κ+1+τ
  let A := 1-τ^2
  have hb : 0 < b := by dsimp [b]; positivity
  have hbudget : 0 ≤ A^2/(4*b) + κ*(1-x)^2 := by positivity
  refine max_le hbudget ?_
  by_cases htop : 1 ≤ x
  · have hp : 0 ≤ x^2-τ^2 :=
      sub_nonneg.mpr (pow_le_pow_left₀ hτ (hτ₁.trans htop) _)
    exact (mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr htop)).trans hbudget
  · have hx₁ := (lt_of_not_ge htop).le
    by_cases hlow : x ≤ τ
    · have hp : x^2-τ^2 ≤ 0 := sub_nonpos.mpr (pow_le_pow_left₀ hx hlow _)
      exact (mul_nonpos_of_nonpos_of_nonneg hp (sub_nonneg.mpr hx₁)).trans hbudget
    · have hf := mul_nonneg (sub_nonneg.mpr (lt_of_not_ge hlow).le) (sq_nonneg (1-x))
      have hs : A*(1-x) - b*(1-x)^2 ≤ A^2/(4*b) :=
        (le_div_iff₀ (mul_pos (by norm_num) hb)).mpr (by
          nlinarith only [sq_nonneg (A-2*b*(1-x))])
      have hpoly : (x^2-τ^2)*(1-x) ≤ A*(1-x) - (1+τ)*(1-x)^2 := by
        dsimp [A]
        nlinarith only [hf]
      dsimp only [b] at hs
      exact hpoly.trans (by linarith only [hs])

#print axioms fourOffsetSharpSlack_le_simple_bound
#print axioms fourOffsetSharpSlack_isLeast

private theorem fourOffset_pos_le_unit_centered_square {x τ δ : ℝ}
    (hx : 0 ≤ x) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hδ : 0 < δ) :
    max 0 ((x^2 - τ^2) * (1 - x)) ≤
      ((1 - τ^2) / (2 * δ)) * ((x - 1)^2 + δ^2) := by
  have hcoef : 0 ≤ 1 - τ^2 := sub_nonneg.mpr (pow_le_one₀ hτ hτ₁)
  have hden : 0 < 2 * δ := by positivity
  have hright : 0 ≤ ((1 - τ^2) / (2 * δ)) * ((x - 1)^2 + δ^2) :=
    mul_nonneg (div_nonneg hcoef hden.le) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  apply max_le hright
  by_cases htop : 1 ≤ x
  · exact (mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (pow_le_pow_left₀ hτ (hτ₁.trans htop) _))
      (sub_nonpos.mpr htop)).trans hright
  have hx₁ : x ≤ 1 := (lt_of_not_ge htop).le
  have hcap : x^2 - τ^2 ≤ 1 - τ^2 :=
    sub_le_sub_right (pow_le_one₀ hx hx₁) _
  have hyoung : 1 - x ≤ ((x - 1)^2 + δ^2) / (2 * δ) :=
    (le_div_iff₀ hden).mpr (by nlinarith [sq_nonneg (x - 1 + δ)])
  calc
    _ ≤ (1 - τ^2) * (1 - x) := mul_le_mul_of_nonneg_right hcap (sub_nonneg.mpr hx₁)
    _ ≤ (1 - τ^2) * (((x - 1)^2 + δ^2) / (2 * δ)) :=
      mul_le_mul_of_nonneg_left hyoung hcoef
    _ = _ := by ring

/-- Trade a positive tolerance for a quadratic centered at the stationary
ratio. The contribution of an offset-independent return is proportional to
the tolerance. -/
theorem fourOffsetWindow_le_unit_centered_ratio {L d s : ℕ} (hfit : d + 3 * s + 2 ≤ L)
    {Z q δ : ℝ} (hZ : 0 < Z) (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hδ : 0 < δ) :
    fourOffsetWindow D L d s Z q ≤
      ((1 - (q^s)^2) / (2 * δ)) *
        (D.ratio L Z (d + 2*s) - 2 * D.ratio L Z (d+s) +
          (1 + δ^2) * D.ratio L Z d) := by
  simpa only [one_pow, mul_one] using fourOffsetWindow_le_quadratic_ratio D hfit
    (c := 1) (extra := δ^2) hZ hq hq₁
    (fun x hx => fourOffset_pos_le_unit_centered_square hx (pow_nonneg hq s)
      (pow_le_one₀ hq hq₁) hδ)

#print axioms fourOffsetWindow_le_unit_centered_ratio

#print axioms fourOffsetWindow_le_centered_ratio

/-- Retain the original positive four-offset term where both of its
dimensionless spectral factors exceed the edge tolerance. -/
def fourOffsetInteriorWeight (L d s : ℕ) (q ε : ℝ) (i j : ι) : ℝ :=
  if ε < (D.ρ j / D.ρ i) ^ (2 * s) - q ^ (2 * s) ∧
      ε < 1 - (D.ρ j / D.ρ i) ^ s then
    max 0 (fourOffsetPairExcess D L d s q i j)
  else 0

omit [DecidableEq ι] in
/-- Removing the edge strips costs at most ε times the original marked
weight, with the same estimate for vacuum and excited incoming states. -/
private theorem fourOffsetPositive_le_edge_add_interior {L d s : ℕ}
    (hfit : d + 3 * s + 2 ≤ L) {q ε : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (hε : 0 ≤ ε) (i j : ι) :
    max 0 (fourOffsetPairExcess D L d s q i j) ≤
      ε * pairWeight D L d i j + fourOffsetInteriorWeight D L d s q ε i j := by
  have hW := pairWeight_nonneg D L d i j
  unfold fourOffsetInteriorWeight
  split
  · exact le_add_of_nonneg_left (mul_nonneg hε hW)
  · rename_i hedge
    rw [add_zero]
    apply max_le (mul_nonneg hε hW)
    by_cases hwin : q * D.ρ i < D.ρ j ∧ D.ρ j < D.ρ i
    · have hip := (D.ρ_nonneg j).trans_lt hwin.2
      let r := D.ρ j / D.ρ i
      have hr : 0 ≤ r := div_nonneg (D.ρ_nonneg j) hip.le
      have hr₁ : r ≤ 1 := (div_le_iff₀ hip).mpr (by simpa using hwin.2.le)
      have hqr : q ≤ r := (le_div_iff₀ hip).mpr hwin.1.le
      have ha : 0 ≤ r ^ (2 * s) - q ^ (2 * s) :=
        sub_nonneg.mpr (pow_le_pow_left₀ hq hqr _)
      have hb : 0 ≤ 1 - r ^ s := sub_nonneg.mpr (pow_le_one₀ hr hr₁)
      have ha₁ : r ^ (2 * s) - q ^ (2 * s) ≤ 1 :=
        (sub_le_self _ (pow_nonneg hq _)).trans (pow_le_one₀ hr hr₁)
      have hb₁ : 1 - r ^ s ≤ 1 := sub_le_self _ (pow_nonneg hr _)
      have hs : (r ^ (2 * s) - q ^ (2 * s)) * (1 - r ^ s) ≤ ε := by
        by_cases hA : r ^ (2 * s) - q ^ (2 * s) ≤ ε
        · exact (mul_le_of_le_one_right ha hb₁).trans hA
        · have hB : 1 - r ^ s ≤ ε :=
            le_of_not_gt (fun hB => hedge ⟨lt_of_not_ge hA, hB⟩)
          exact (mul_le_of_le_one_left hb ha₁).trans hB
      rw [fourOffsetPairExcess_eq D hfit q hip.ne', mul_assoc, mul_comm ε]
      exact mul_le_mul_of_nonneg_left hs hW
    · exact (fourOffsetPairExcess_nonpos_of_off_window D hfit hq hq₁ hwin).trans
        (mul_nonneg hε hW)

/-- Positive interior excess with the unchanged finite-cylinder partition. -/
def fourOffsetInteriorWindow (L d s : ℕ) (Z q ε : ℝ) : ℝ :=
  (∑' i, ∑' j, fourOffsetInteriorWeight D L d s q ε i j) / Z

theorem fourOffsetWindow_le_edge_add_interior {L d s : ℕ}
    (hfit : d + 3 * s + 2 ≤ L) {Z q ε : ℝ} (hZ : 0 < Z)
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hε : 0 ≤ ε) :
    fourOffsetWindow D L d s Z q ≤
      ε * D.ratio L Z d + fourOffsetInteriorWindow D L d s Z q ε := by
  have h₀ : 2 ≤ L - d := by omega
  have hI (i j : ι) : 0 ≤ fourOffsetInteriorWeight D L d s q ε i j ∧
      fourOffsetInteriorWeight D L d s q ε i j ≤ pairWeight D L d i j := by
    unfold fourOffsetInteriorWeight
    split
    · exact ⟨le_max_left _ _, fourOffsetPositive_le_pairWeight D hfit hq hq₁ i j⟩
    · exact ⟨le_rfl, pairWeight_nonneg D L d i j⟩
  have hr (i : ι) := summable_pairWeight_row D L d i
  have hp (i : ι) := (hr i).of_nonneg_of_le (fun j => le_max_left 0
    (fourOffsetPairExcess D L d s q i j)) (fourOffsetPositive_le_pairWeight D hfit hq hq₁ i)
  have hι (i : ι) := (hr i).of_nonneg_of_le (fun j => (hI i j).1) (fun j => (hI i j).2)
  have hrow (i : ι) :
      (∑' j, max 0 (fourOffsetPairExcess D L d s q i j)) ≤
        ε * (∑' j, pairWeight D L d i j) + ∑' j, fourOffsetInteriorWeight D L d s q ε i j := by
    have h := (hp i).tsum_le_tsum
      (fourOffsetPositive_le_edge_add_interior D hfit hq hq₁ hε i)
      (((hr i).mul_left ε).add (hι i))
    rwa [Summable.tsum_add ((hr i).mul_left ε) (hι i), tsum_mul_left] at h
  have ho := summable_pairWeight_outer D h₀
  have hpo := ho.of_nonneg_of_le (fun i => tsum_nonneg (fun j => le_max_left 0
    (fourOffsetPairExcess D L d s q i j))) (fun i => (hp i).tsum_le_tsum
      (fourOffsetPositive_le_pairWeight D hfit hq hq₁ i) (hr i))
  have hio := ho.of_nonneg_of_le (fun i => tsum_nonneg (fun j => (hI i j).1))
    (fun i => (hι i).tsum_le_tsum (fun j => (hI i j).2) (hr i))
  have h := hpo.tsum_le_tsum hrow ((ho.mul_left ε).add hio)
  rw [Summable.tsum_add (ho.mul_left ε) hio, tsum_mul_left] at h
  simpa only [SpectralPairData.ratio, SpectralPairData.numer, fourOffsetWindow,
    fourOffsetInteriorWindow, add_div, mul_div_assoc, tsum_pairWeight_row]
    using div_le_div_of_nonneg_right h hZ.le

#print axioms fourOffsetWindow_le_edge_add_interior

omit [DecidableEq ι] in
private theorem pairWeight_firstDiff_le {L a k s : ℕ} (ha : a ≤ k)
    (hL : k + s + 2 ≤ L) (i j : ι) :
    pairWeight D L k i j - pairWeight D L (k + s) i j ≤
      D.q ^ (k - a) * pairWeight D L a i j +
        (1 - D.q ^ s) * transitionWeight D L a i j := by
  have hq := pow_nonneg D.q_nonneg (k - a)
  have hq' : 0 ≤ 1 - D.q ^ s := sub_nonneg.mpr (pow_le_one₀ D.q_nonneg D.q_le_one)
  have hW := pairWeight_nonneg D L a i j
  have hWin := transitionWeight_nonneg D L a i j
  by_cases hi : D.ρ i = 0
  · have h₁ : L - k ≠ 0 := by omega
    have h₂ : L - (k + s) ≠ 0 := by omega
    have hzero (d : ℕ) (hd : L - d ≠ 0) : pairWeight D L d i j = 0 := by
      simp [pairWeight, hi, zero_pow hd]
    rw [hzero k h₁, hzero (k + s) h₂, sub_self]
    exact add_nonneg (mul_nonneg hq hW) (mul_nonneg hq' hWin)
  let r := D.ρ j / D.ρ i
  have hi' : 0 < D.ρ i := lt_of_le_of_ne (D.ρ_nonneg i) (Ne.symm hi)
  have hr : 0 ≤ r := div_nonneg (D.ρ_nonneg j) hi'.le
  rw [pairWeight_shift D ha (by omega) hi, pairWeight_shift D (by omega : a ≤ k + s)
    (by omega) hi]
  change pairWeight D L a i j * r ^ (k - a) - pairWeight D L a i j * r ^ (k + s - a) ≤ _
  rw [show k + s - a = (k - a) + s by omega, pow_add, ← mul_assoc, ← mul_one_sub]
  by_cases hsmall : r ≤ D.q
  · have hterm : r ^ (k - a) * (1 - r ^ s) ≤ D.q ^ (k - a) := by
      refine (mul_le_of_le_one_right (pow_nonneg hr _) ?_).trans (pow_le_pow_left₀ hr hsmall _)
      linarith [pow_nonneg hr s]
    calc
      pairWeight D L a i j * r ^ (k - a) * (1 - r ^ s)
          = (r ^ (k - a) * (1 - r ^ s)) * pairWeight D L a i j := by ring
      _ ≤ D.q ^ (k - a) * pairWeight D L a i j := mul_le_mul_of_nonneg_right hterm hW
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hq' hWin)
  by_cases hlarge : 1 ≤ r
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hW (pow_nonneg hr _))
      (sub_nonpos.mpr (one_le_pow₀ hlarge))).trans
      (add_nonneg (mul_nonneg hq hW) (mul_nonneg hq' hWin))
  have hqj : D.q * D.ρ i < D.ρ j := (lt_div_iff₀ hi').mp (lt_of_not_ge hsmall)
  have hji : D.ρ j < D.ρ i := by simpa using (div_lt_iff₀ hi').mp (lt_of_not_ge hlarge)
  have hs : 1 - r ^ s ≤ 1 - D.q ^ s :=
    sub_le_sub_left (pow_le_pow_left₀ D.q_nonneg (le_of_not_ge hsmall) s) 1
  have hp : pairWeight D L a i j * r ^ (k - a) ≤ pairWeight D L a i j :=
    mul_le_of_le_one_right hW (pow_le_one₀ hr (le_of_not_ge hlarge))
  rw [transitionWeight, if_pos ⟨hqj, hji⟩]
  calc
    pairWeight D L a i j * r ^ (k - a) * (1 - r ^ s)
        ≤ pairWeight D L a i j * r ^ (k - a) * (1 - D.q ^ s) :=
      mul_le_mul_of_nonneg_left hs (mul_nonneg hW (pow_nonneg hr _))
    _ ≤ pairWeight D L a i j * (1 - D.q ^ s) := mul_le_mul_of_nonneg_right hp hq'
    _ ≤ _ := by rw [mul_comm (pairWeight D L a i j) (1 - D.q ^ s)]
                exact le_add_of_nonneg_left (mul_nonneg hq hW)

/-- Only the small positive transition window survives as a thermal error in
the one-sided first difference, with a prefactor from positive separation. -/
theorem ratio_firstDiff_le_window {L a k s : ℕ} {Z : ℝ} (hZ : 0 < Z)
    (ha : a ≤ k) (hL : k + s + 2 ≤ L) :
    D.ratio L Z k - D.ratio L Z (k + s) ≤
      D.q ^ (k - a) * D.ratio L Z a +
        (1 - D.q ^ s) * transitionWindow D L a Z := by
  have hrow (i : ι) := ((summable_pairWeight_row D L k i).sub
    (summable_pairWeight_row D L (k + s) i)).tsum_le_tsum
    (pairWeight_firstDiff_le D ha hL i)
    (((summable_pairWeight_row D L a i).mul_left _).add
      ((summable_transitionWeight_row D L a i).mul_left _))
  have hrows (i : ι) :
      (∑' j, pairWeight D L k i j) - (∑' j, pairWeight D L (k + s) i j) ≤
        D.q ^ (k - a) * (∑' j, pairWeight D L a i j) +
          (1 - D.q ^ s) * (∑' j, transitionWeight D L a i j) := by
    simpa only [Summable.tsum_sub (summable_pairWeight_row D L k i)
      (summable_pairWeight_row D L (k + s) i), Summable.tsum_add
      ((summable_pairWeight_row D L a i).mul_left _) ((summable_transitionWeight_row D L a i).mul_left _),
      tsum_mul_left] using hrow i
  have hk := summable_pairWeight_outer D (show 2 ≤ L - k by omega)
  have hks := summable_pairWeight_outer D (show 2 ≤ L - (k + s) by omega)
  have has := summable_pairWeight_outer D (show 2 ≤ L - a by omega)
  have hw := summable_transitionWeight_outer D (show 2 ≤ L - a by omega)
  have hsum := (hk.sub hks).tsum_le_tsum hrows ((has.mul_left _).add (hw.mul_left _))
  rw [Summable.tsum_sub hk hks, Summable.tsum_add (has.mul_left _) (hw.mul_left _)] at hsum
  simp only [tsum_mul_left, tsum_pairWeight_row] at hsum
  have h := div_le_div_of_nonneg_right hsum hZ.le
  simpa only [SpectralPairData.ratio, SpectralPairData.numer, transitionWindow,
    sub_div, add_div, mul_div_assoc] using h

/-- First-difference weight of forward transitions at or above the chosen
energy threshold. The threshold is supplied independently of the spectral
gap field in the data. -/
private def hardForwardWeight (L k s : ℕ) (q : ℝ) (i j : ι) : ℝ :=
  if D.ρ j < D.ρ i ∧ D.ρ j ≤ q * D.ρ i then
    pairWeight D L k i j - pairWeight D L (k + s) i j else 0

/-- Normalized hard forward dissipative weight, with the original partition. -/
def hardForwardDissip (L k s : ℕ) (Z q : ℝ) : ℝ :=
  (∑' i, ∑' j, hardForwardWeight D L k s q i j) / Z

omit [DecidableEq ι] in
private theorem hardForwardWeight_bounds {L k s : ℕ} (hL : k + s + 2 ≤ L)
    (q : ℝ) (i j : ι) :
    0 ≤ hardForwardWeight D L k s q i j ∧
      hardForwardWeight D L k s q i j ≤ pairWeight D L k i j := by
  unfold hardForwardWeight
  split_ifs with h
  · have hi := (D.ρ_nonneg j).trans_lt h.1
    have hr := (div_le_one hi).mpr h.1.le
    have hp := pairWeight_shift D (L := L) (by omega : k ≤ k + s) (by omega) (i := i) (j := j) hi.ne'
    rw [show k + s - k = s by omega] at hp
    refine ⟨sub_nonneg.mpr ?_, sub_le_self _ (pairWeight_nonneg D L _ i j)⟩
    rw [hp]
    exact mul_le_of_le_one_right (pairWeight_nonneg D L k i j)
      (pow_le_one₀ (div_nonneg (D.ρ_nonneg j) hi.le) hr)
  · exact ⟨le_rfl, pairWeight_nonneg D L k i j⟩

private theorem summable_hardForwardWeight_row {L k s : ℕ} (hL : k+s+2 ≤ L)
    (q : ℝ) (i : ι) : Summable (hardForwardWeight D L k s q i) :=
  (summable_pairWeight_row D L k i).of_nonneg_of_le
    (fun j => (hardForwardWeight_bounds D hL q i j).1)
    (fun j => (hardForwardWeight_bounds D hL q i j).2)

private theorem summable_hardForwardWeight_outer {L k s : ℕ} (hL : k+s+2 ≤ L)
    (q : ℝ) : Summable (fun i => ∑' j, hardForwardWeight D L k s q i j) :=
  (summable_pairWeight_outer D (by omega : 2 ≤ L-k)).of_nonneg_of_le
    (fun i => tsum_nonneg fun j => (hardForwardWeight_bounds D hL q i j).1)
    (fun i => (summable_hardForwardWeight_row D hL q i).tsum_le_tsum
      (fun j => (hardForwardWeight_bounds D hL q i j).2) (summable_pairWeight_row D L k i))

omit [DecidableEq ι] in
private theorem pairWeight_firstDiff_le_soft_add_hard {L k s : ℕ} (hL : k + s + 2 ≤ L)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (i j : ι) :
    pairWeight D L k i j - pairWeight D L (k + s) i j ≤
      (1 - q ^ s) * pairWeight D L k i j + hardForwardWeight D L k s q i j := by
  have h0 := pairWeight_nonneg D L k i j
  have hq := sub_nonneg.mpr (pow_le_one₀ hq0 hq1 (n := s))
  have hh0 := (hardForwardWeight_bounds D hL q i j).1
  by_cases hi : D.ρ i = 0
  · have hzero (t : ℕ) (ht : L - t ≠ 0) : pairWeight D L t i j = 0 := by
      simp [pairWeight, hi, zero_pow ht]
    rw [hzero k (by omega), hzero (k+s) (by omega), sub_self, mul_zero, zero_add]
    exact hh0
  have hi' : 0 < D.ρ i := lt_of_le_of_ne (D.ρ_nonneg i) (Ne.symm hi)
  by_cases hHard : D.ρ j < D.ρ i ∧ D.ρ j ≤ q * D.ρ i
  · rw [hardForwardWeight, if_pos hHard]
    exact le_add_of_nonneg_left (mul_nonneg hq h0)
  · have hr : q ≤ D.ρ j / D.ρ i := by
      apply (le_div_iff₀ hi').mpr
      by_cases hf : D.ρ j < D.ρ i
      · exact le_of_lt (lt_of_not_ge fun hle => hHard ⟨hf, hle⟩)
      · exact (mul_le_of_le_one_left hi'.le hq1).trans (le_of_not_gt hf)
    have hp := pairWeight_shift D (L := L) (by omega : k ≤ k + s) (by omega) (i := i) (j := j) hi
    rw [show k + s - k = s by omega] at hp
    rw [hp, ← mul_one_sub, mul_comm (1 - q ^ s)]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_left₀ hq0 hr s) 1) h0).trans
      (le_add_of_nonneg_right hh0)

/-- The signed change in the original reflection order gives a lower bound
on hard forward dissipation. Downward transitions only reduce the observed
change, and all soft positive transitions cost at most the separated return
times `1 - q^s`. -/
theorem ratio_firstDiff_le_soft_add_hard {L k s : ℕ} {Z q : ℝ}
    (hZ : 0 < Z) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hL : k + s + 2 ≤ L) :
    D.ratio L Z k - D.ratio L Z (k + s) ≤
      (1 - q ^ s) * D.ratio L Z k + hardForwardDissip D L k s Z q := by
  have hrow (i : ι) :
      (∑' j, pairWeight D L k i j) - (∑' j, pairWeight D L (k+s) i j) ≤
        (1 - q ^ s) * (∑' j, pairWeight D L k i j) + (∑' j, hardForwardWeight D L k s q i j) := by
    have hu := summable_pairWeight_row D L k i
    have hv := summable_pairWeight_row D L (k+s) i
    have hw := hu.mul_left (1 - q ^ s)
    have h := (hu.sub hv).tsum_le_tsum (pairWeight_firstDiff_le_soft_add_hard D hL hq0 hq1 i)
      (hw.add (summable_hardForwardWeight_row D hL q i))
    simpa only [hu.tsum_sub hv, hw.tsum_add (summable_hardForwardWeight_row D hL q i), tsum_mul_left] using h
  have hk := summable_pairWeight_outer D (show 2 ≤ L - k by omega)
  have hks := summable_pairWeight_outer D (show 2 ≤ L - (k+s) by omega)
  have hh := summable_hardForwardWeight_outer D hL q
  have hw := hk.mul_left (1 - q ^ s)
  have h := (hk.sub hks).tsum_le_tsum hrow (hw.add hh)
  rw [hk.tsum_sub hks, hw.tsum_add hh] at h
  simp only [tsum_mul_left, tsum_pairWeight_row] at h
  simpa only [SpectralPairData.ratio, SpectralPairData.numer, hardForwardDissip,
    sub_div, add_div, mul_div_assoc] using div_le_div_of_nonneg_right h hZ.le

/-- High positive transition differences have a uniform exponential
suppression between two separated observations of the same ordered mark. -/
theorem hardForwardDissip_le_earlier {L a k s : ℕ} {Z q : ℝ}
    (hZ : 0 < Z) (hq : 0 ≤ q) (ha : a ≤ k) (hL : k + s + 2 ≤ L) :
    hardForwardDissip D L k s Z q ≤ q ^ (k-a) * D.ratio L Z a := by
  have hp (i j : ι) :
      hardForwardWeight D L k s q i j ≤ q ^ (k-a) * pairWeight D L a i j := by
    unfold hardForwardWeight
    split_ifs with h
    · have hi : 0 < D.ρ i := (D.ρ_nonneg j).trans_lt h.1
      have hquot : D.ρ j / D.ρ i ≤ q := (div_le_iff₀ hi).mpr h.2
      calc
        _ ≤ pairWeight D L k i j := sub_le_self _ (pairWeight_nonneg D L _ i j)
        _ = pairWeight D L a i j * (D.ρ j / D.ρ i) ^ (k-a) :=
          pairWeight_shift D ha (by omega) hi.ne'
        _ ≤ pairWeight D L a i j * q ^ (k-a) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (D.ρ_nonneg j) hi.le) hquot _)
            (pairWeight_nonneg D L a i j)
        _ = _ := mul_comm _ _
    · exact mul_nonneg (pow_nonneg hq _) (pairWeight_nonneg D L a i j)
  have hrow (i : ι) :
      (∑' j, hardForwardWeight D L k s q i j) ≤ q ^ (k-a) * (∑' j, pairWeight D L a i j) := by
    rw [← tsum_mul_left]
    exact (summable_hardForwardWeight_row D hL q i).tsum_le_tsum (hp i)
      ((summable_pairWeight_row D L a i).mul_left _)
  have hs := (summable_hardForwardWeight_outer D hL q).tsum_le_tsum hrow
    ((summable_pairWeight_outer D (by omega : 2 ≤ L-a)).mul_left _)
  simp only [tsum_mul_left, tsum_pairWeight_row] at hs
  simpa only [hardForwardDissip, SpectralPairData.ratio, SpectralPairData.numer, mul_div_assoc] using
    div_le_div_of_nonneg_right hs hZ.le

omit [DecidableEq ι] in
private theorem hardForwardWeight_sub_eq_band {L k s : ℕ} {qFar qNear : ℝ}
    (hq : qFar ≤ qNear) (i j : ι) :
    hardForwardWeight D L k s qNear i j - hardForwardWeight D L k s qFar i j =
      if D.ρ j < D.ρ i ∧ qFar * D.ρ i < D.ρ j ∧ D.ρ j ≤ qNear * D.ρ i then
        pairWeight D L k i j - pairWeight D L (k+s) i j else 0 := by
  have hq' := mul_le_mul_of_nonneg_right hq (D.ρ_nonneg i)
  unfold hardForwardWeight
  by_cases hdown : D.ρ j < D.ρ i
  · by_cases hfar : D.ρ j ≤ qFar * D.ρ i
    · simp [hdown, hfar, hfar.trans hq', hfar.not_gt]
    · simp [hdown, hfar, lt_of_not_ge hfar]
  · simp [hdown]

/-- The difference of two nested hard weights is exactly the sum over the
intervening ratio band, with its lower ratio endpoint excluded. -/
theorem hardForwardDissip_sub_eq_band {L k s : ℕ} {Z qFar qNear : ℝ}
    (hL : k + s + 2 ≤ L) (hq : qFar ≤ qNear) :
    hardForwardDissip D L k s Z qNear - hardForwardDissip D L k s Z qFar =
      (∑' i, ∑' j, if D.ρ j < D.ρ i ∧ qFar * D.ρ i < D.ρ j ∧ D.ρ j ≤ qNear * D.ρ i then
        pairWeight D L k i j - pairWeight D L (k+s) i j else 0) / Z := by
  unfold hardForwardDissip
  rw [← sub_div, ← (summable_hardForwardWeight_outer D hL qNear).tsum_sub
    (summable_hardForwardWeight_outer D hL qFar)]
  congr 1
  apply tsum_congr
  intro i
  rw [← (summable_hardForwardWeight_row D hL qNear i).tsum_sub
    (summable_hardForwardWeight_row D hL qFar i)]
  apply tsum_congr
  intro j
  exact hardForwardWeight_sub_eq_band D hq i j

/-- On one fixed period and mark, forward dissipation in a ratio band
persists at all later separations before the complementary leg closes.
The lower bound uses the far ratio endpoint, so it does not require
a lower bound on the full spectrum. -/
theorem hardForwardDissip_band_ge_later {L a k s : ℕ} {Z qFar qNear : ℝ}
    (hZ : 0 < Z) (hFar : 0 ≤ qFar) (hBand : qFar ≤ qNear) (ha : a ≤ k)
    (hL : k + s + 2 ≤ L) :
    qFar ^ (k-a) * (hardForwardDissip D L a s Z qNear - hardForwardDissip D L a s Z qFar) ≤
      hardForwardDissip D L k s Z qNear - hardForwardDissip D L k s Z qFar := by
  let weight (r : ℕ) (i j : ι) :=
    hardForwardWeight D L r s qNear i j - hardForwardWeight D L r s qFar i j
  have weight_eq (r : ℕ) (i j : ι) :
      weight r i j =
        if D.ρ j < D.ρ i ∧ qFar * D.ρ i < D.ρ j ∧ D.ρ j ≤ qNear * D.ρ i then
          pairWeight D L r i j - pairWeight D L (r+s) i j else 0 := by
    exact hardForwardWeight_sub_eq_band D hBand i j
  have hLater (i j : ι) : qFar ^ (k-a) * weight a i j ≤ weight k i j := by
    rw [weight_eq, weight_eq]
    split_ifs with h
    · have hi := (D.ρ_nonneg j).trans_lt h.1
      have hr := div_nonneg (D.ρ_nonneg j) hi.le
      have hq := (le_div_iff₀ hi).mpr h.2.1.le
      have hp := pairWeight_shift D ha (by omega : k ≤ L) (i := i) (j := j) hi.ne'
      have hps := pairWeight_shift D (Nat.add_le_add_right ha s) (by omega : k + s ≤ L)
        (i := i) (j := j) hi.ne'
      rw [show k + s - (a + s) = k - a by omega] at hps
      rw [hp, hps, ← sub_mul, mul_comm (qFar ^ (k-a))]
      have hw := (hardForwardWeight_bounds D (by omega : a+s+2 ≤ L) qNear i j).1
      have hNear : D.ρ j < D.ρ i ∧ D.ρ j ≤ qNear * D.ρ i := ⟨h.1, h.2.2⟩
      simp only [hardForwardWeight, if_pos hNear] at hw
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hFar hq _) hw
    · simp
  have hRows (r : ℕ) (hr : r + s + 2 ≤ L) (i : ι) : Summable (weight r i) :=
    (summable_hardForwardWeight_row D hr qNear i).sub (summable_hardForwardWeight_row D hr qFar i)
  have hSum (r : ℕ) (hr : r + s + 2 ≤ L) : Summable (fun i => ∑' j, weight r i j) := by
    have heq : (fun i => ∑' j, weight r i j) =
        fun i => (∑' j, hardForwardWeight D L r s qNear i j) -
          (∑' j, hardForwardWeight D L r s qFar i j) := by
      funext i
      exact (summable_hardForwardWeight_row D hr qNear i).tsum_sub
        (summable_hardForwardWeight_row D hr qFar i)
    rw [heq]
    exact (summable_hardForwardWeight_outer D hr qNear).sub
      (summable_hardForwardWeight_outer D hr qFar)
  have hrow (i : ι) : qFar ^ (k-a) * (∑' j, weight a i j) ≤ ∑' j, weight k i j := by
    rw [← tsum_mul_left]
    exact ((hRows a (by omega) i).mul_left _).tsum_le_tsum (hLater i) (hRows k hL i)
  have hs : qFar ^ (k-a) * (∑' i, ∑' j, weight a i j) ≤ ∑' i, ∑' j, weight k i j := by
    rw [← tsum_mul_left]
    exact ((hSum a (by omega)).mul_left _).tsum_le_tsum hrow (hSum k hL)
  have heq (r : ℕ) (hr : r+s+2 ≤ L) :
      hardForwardDissip D L r s Z qNear - hardForwardDissip D L r s Z qFar =
        (∑' i, ∑' j, weight r i j) / Z := by
    rw [hardForwardDissip_sub_eq_band D hr hBand]
    simp only [weight_eq]
  rw [heq a (by omega), heq k hL, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hs hZ.le

theorem pow_mul_one_sub_pow_le {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (d s : ℕ) : r ^ d * (1 - r ^ s) ≤ (s : ℝ) / ((d : ℝ) + 1) := by
  have hs : 1 - r ^ s ≤ (s : ℝ) * (1 - r) := by
    rw [← geom_sum_mul_neg]
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hr₁)
    simpa using (Finset.sum_le_sum fun i (_ : i ∈ Finset.range s) => pow_le_one₀ hr hr₁)
  have hd : ((d : ℝ) + 1) * r ^ d ≤ ∑ i ∈ Finset.range (d + 1), r ^ i := by
    simpa using (Finset.sum_le_sum fun i (hi : i ∈ Finset.range (d + 1)) =>
      pow_le_pow_of_le_one hr hr₁ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  have h := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hr₁)
  rw [geom_sum_mul_neg] at h
  apply (le_div_iff₀ (by positivity)).2
  calc
    r ^ d * (1 - r ^ s) * ((d : ℝ) + 1) ≤
        r ^ d * ((s : ℝ) * (1 - r)) * ((d : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (pow_nonneg hr _)) (by positivity)
    _ = (s : ℝ) * (((d : ℝ) + 1) * r ^ d * (1 - r)) := by ring
    _ ≤ (s : ℝ) * (1 - r ^ (d + 1)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ s := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (pow_nonneg hr (d + 1))]

omit [DecidableEq ι] in
private theorem pairWeight_firstDiff_le_polynomial {L a k s : ℕ} (ha : a ≤ k)
    (hL : k + s + 2 ≤ L) (i j : ι) :
    pairWeight D L k i j - pairWeight D L (k + s) i j ≤
      ((s : ℝ) / (((k - a : ℕ) : ℝ) + 1)) * pairWeight D L a i j := by
  have hcoef : 0 ≤ (s : ℝ) / (((k - a : ℕ) : ℝ) + 1) := by positivity
  have hW := pairWeight_nonneg D L a i j
  by_cases hi : D.ρ i = 0
  · have hzero (d : ℕ) (hd : L - d ≠ 0) : pairWeight D L d i j = 0 := by
      simp [pairWeight, hi, zero_pow hd]
    rw [hzero k (by omega), hzero (k + s) (by omega), sub_self]
    exact mul_nonneg hcoef hW
  let r := D.ρ j / D.ρ i
  have hr : 0 ≤ r := div_nonneg (D.ρ_nonneg j) (D.ρ_nonneg i)
  rw [pairWeight_shift D ha (by omega) hi, pairWeight_shift D (by omega : a ≤ k + s)
    (by omega) hi]
  change pairWeight D L a i j * r ^ (k - a) - pairWeight D L a i j * r ^ (k + s - a) ≤ _
  rw [show k + s - a = (k - a) + s by omega, pow_add, ← mul_assoc, ← mul_one_sub, mul_assoc]
  by_cases hr₁ : r ≤ 1
  · rw [mul_comm _ (pairWeight D L a i j)]
    exact mul_le_mul_of_nonneg_left (pow_mul_one_sub_pow_le hr hr₁ (k - a) s) hW
  · exact (mul_nonpos_of_nonneg_of_nonpos hW (mul_nonpos_of_nonneg_of_nonpos
      (pow_nonneg hr _) (sub_nonpos.mpr (one_le_pow₀ (le_of_not_ge hr₁))))).trans
      (mul_nonneg hcoef hW)

/-- The clipped transition ratio puts every transition on the unit interval. -/
def clippedRatioPoint (s : ℕ) (i j : ι) : ℝ :=
  min 1 ((D.ρ j / D.ρ i) ^ s)

omit [DecidableEq ι] in
theorem clippedRatioPoint_mem_Icc (s : ℕ) (i j : ι) :
    clippedRatioPoint D s i j ∈ Set.Icc 0 1 :=
  ⟨le_min zero_le_one (pow_nonneg (div_nonneg (D.ρ_nonneg j) (D.ρ_nonneg i)) _),
    min_le_left _ _⟩

/-- Apply a test to the clipped points with the exact initial marked weights
and the original periodic partition. -/
def clippedRatioEval (L d s : ℕ) (Z : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∑' i, ∑' j, pairWeight D L d i j * f (clippedRatioPoint D s i j)) / Z

omit [DecidableEq ι] in
private theorem pairWeight_mul_clippedRatioPoint_pow {L d s n : ℕ}
    (hfit : d + n * s + 2 ≤ L) (i j : ι) :
    pairWeight D L d i j * clippedRatioPoint D s i j ^ n =
      min (pairWeight D L d i j) (pairWeight D L (d + n * s) i j) := by
  by_cases hi : D.ρ i = 0
  · have hzero (k : ℕ) (hk : L - k ≠ 0) : pairWeight D L k i j = 0 := by
      simp [pairWeight, hi, zero_pow hk]
    rw [hzero d (by omega), hzero (d + n * s) (by omega)]
    simp
  rw [pairWeight_shift D (a := d) (k := d + n * s) (by omega) (by omega) hi]
  rw [Nat.add_sub_cancel_left, Nat.mul_comm n s, pow_mul]
  let x := (D.ρ j / D.ρ i) ^ s
  have hx : 0 ≤ x := pow_nonneg (div_nonneg (D.ρ_nonneg j) (D.ρ_nonneg i)) _
  have hW := pairWeight_nonneg D L d i j
  change pairWeight D L d i j * (min 1 x) ^ n =
    min (pairWeight D L d i j) (pairWeight D L d i j * x ^ n)
  by_cases h : x ≤ 1
  · rw [min_eq_right h, min_eq_right (mul_le_of_le_one_right hW (pow_le_one₀ hx h))]
  · rw [min_eq_left (le_of_not_ge h), one_pow, mul_one,
      min_eq_left (le_mul_of_one_le_right hW (one_le_pow₀ (le_of_not_ge h)))]

omit [DecidableEq ι] in
private theorem pairWeight_compl_eq (D' : SpectralPairData ι) (hρ : D'.ρ = D.ρ)
    (hc : ∀ i j, D'.c i j = D.c j i) {L k : ℕ} (hk : k ≤ L) (i j : ι) :
    pairWeight D L k i j = pairWeight D' L (L - k) j i := by
  simp only [pairWeight, hρ, hc, show L - (L - k) = k by omega]
  ring

private theorem ratio_sub_clippedRatioEval_eq_pairDefect {L d s n : ℕ}
    (hfit : d + n * s + 2 ≤ L) (Z : ℝ) :
    D.ratio L Z (d + n * s) - clippedRatioEval D L d s Z (fun x => x ^ n) =
      (∑' i, ∑' j, (pairWeight D L (d + n * s) i j -
        min (pairWeight D L d i j) (pairWeight D L (d + n * s) i j))) / Z := by
  let W := pairWeight D L (d + n * s)
  let A := fun i j => min (pairWeight D L d i j) (W i j)
  have hA_nonneg (i j : ι) : 0 ≤ A i j :=
    le_min (pairWeight_nonneg D L d i j) (pairWeight_nonneg D L (d + n * s) i j)
  have hW (i : ι) : Summable (W i) := summable_pairWeight_row D L (d + n * s) i
  have hA (i : ι) : Summable (A i) :=
    (hW i).of_nonneg_of_le (hA_nonneg i) (fun _ => min_le_right _ _)
  have hWsum : Summable (fun i => ∑' j, W i j) := summable_pairWeight_outer D (by omega)
  have hAsum : Summable (fun i => ∑' j, A i j) :=
    hWsum.of_nonneg_of_le (fun i => tsum_nonneg (hA_nonneg i))
      (fun i => (hA i).tsum_le_tsum (fun _ => min_le_right _ _) (hW i))
  have hsum : (∑' i, ∑' j, W i j) - (∑' i, ∑' j, A i j) = ∑' i, ∑' j, (W i j - A i j) := by
    rw [← Summable.tsum_sub hWsum hAsum]
    exact tsum_congr (fun i => (Summable.tsum_sub (hW i) (hA i)).symm)
  unfold SpectralPairData.ratio SpectralPairData.numer clippedRatioEval
  rw [← sub_div]
  simp_rw [pairWeight_mul_clippedRatioPoint_pow D hfit, ← tsum_pairWeight_row]
  exact congrArg (fun x => x / Z) hsum

/-- The clipping correction is exactly a positive forward decrement of
the transposed mark at the complementary separation, with the same partition. -/
theorem ratio_sub_clippedRatioEval_eq_opposite_decrement (D' : SpectralPairData ι)
    (hρ : D'.ρ = D.ρ) (hc : ∀ i j, D'.c i j = D.c j i)
    {L d s n : ℕ} (hd : 2 ≤ d) (hfit : d + n * s + 2 ≤ L) (Z : ℝ) :
    D.ratio L Z (d + n * s) - clippedRatioEval D L d s Z (fun x => x ^ n) =
      clippedRatioEval D' L (L - (d + n * s)) (n * s) Z (fun x => 1 - x) := by
  let k := d + n * s
  let R (i j : ι) := pairWeight D L k i j - min (pairWeight D L d i j) (pairWeight D L k i j)
  have hR₀ (i j : ι) : 0 ≤ R i j := sub_nonneg.mpr (min_le_right _ _)
  have hRW (i j : ι) : R i j ≤ pairWeight D L k i j :=
    sub_le_self _ (le_min (pairWeight_nonneg D L d i j) (pairWeight_nonneg D L k i j))
  have hR : Summable (Function.uncurry R) := by
    apply (summable_prod_of_nonneg (fun ij => hR₀ ij.1 ij.2)).mpr
    have hRow (i : ι) :
        Summable (R i) := (summable_pairWeight_row D L k i).of_nonneg_of_le (hR₀ i) (hRW i)
    exact ⟨hRow, (summable_pairWeight_outer D (by dsimp [k]; omega)).of_nonneg_of_le
      (fun i => tsum_nonneg (hR₀ i))
      (fun i => (hRow i).tsum_le_tsum (hRW i) (summable_pairWeight_row D L k i))⟩
  have hSwap (i j : ι) : R j i =
      pairWeight D' L (L - k) i j * (1 - clippedRatioPoint D' (n * s) i j) := by
    have hLeg : (L - k) + 1 * (n * s) = L - d := by dsimp [k]; omega
    have hTail : (L - k) + 1 * (n * s) + 2 ≤ L := by rw [hLeg]; omega
    have hClip := pairWeight_mul_clippedRatioPoint_pow D' hTail i j
    rw [pow_one, hLeg] at hClip
    unfold R
    rw [pairWeight_compl_eq D D' hρ hc (show d ≤ L by omega),
      pairWeight_compl_eq D D' hρ hc (show k ≤ L by dsimp [k]; omega),
      mul_sub, mul_one, hClip, min_comm]
  rw [ratio_sub_clippedRatioEval_eq_pairDefect D hfit]
  unfold clippedRatioEval
  change (∑' i, ∑' j, R i j) / Z = _
  have hComm : (∑' i, ∑' j, R i j) = ∑' j, ∑' i, R i j := hR.tsum_comm.symm
  rw [hComm]
  simp_rw [hSwap]
  rfl

set_option maxHeartbeats 1000000 in
/-- The clipped moments are below the exact marked moments. Their discrepancy
is paid for by the earlier return of the opposite mark, with a
stride-to-complement coefficient. -/
theorem ratio_sub_clippedRatioEval_bounds (D' : SpectralPairData ι)
    (hρ : D'.ρ = D.ρ) (hc : ∀ i j, D'.c i j = D.c j i)
    {L d s n a : ℕ} (hd : 2 ≤ d) (hfit : d + n * s + 2 ≤ L)
    (ha : a ≤ L - (d + n * s)) {Z : ℝ} (hZ : 0 < Z) :
    let C := clippedRatioEval D L d s Z (fun x => x ^ n)
    0 ≤ D.ratio L Z (d + n * s) - C ∧
      D.ratio L Z (d + n * s) - C ≤
        ((n * s : ℕ) : ℝ) / (((L - (d + n * s) - a : ℕ) : ℝ) + 1) *
          D'.ratio L Z a := by
  let k := d + n * s
  let b := ((n * s : ℕ) : ℝ) / (((L - k - a : ℕ) : ℝ) + 1)
  let W := pairWeight D L k
  let A := pairWeight D L d
  let X := pairWeight D' L a
  let E := fun i j => W i j - min (A i j) (W i j)
  have hE₀ (i j : ι) : 0 ≤ E i j := sub_nonneg.mpr (min_le_right _ _)
  have hE₁ (i j : ι) : E i j ≤ W i j :=
    sub_le_self _ (le_min (pairWeight_nonneg D L d i j) (pairWeight_nonneg D L k i j))
  have hE' (i j : ι) : E i j ≤ b * X j i := by
    by_cases h : W i j ≤ A i j
    · simpa [E, min_eq_right h] using
        mul_nonneg (show 0 ≤ b by dsimp [b]; positivity) (pairWeight_nonneg D' L a j i)
    · have hb := pairWeight_firstDiff_le_polynomial D' (L := L) (a := a)
        (k := L - k) (s := n * s) ha (by dsimp [k]; omega) j i
      rw [show L - k + n * s = L - d by dsimp [k]; omega] at hb
      simp only [E, min_eq_left (le_of_not_ge h), W, A, X, b]
      rw [pairWeight_compl_eq D D' hρ hc (by dsimp [k]; omega),
        pairWeight_compl_eq D D' hρ hc (by omega : d ≤ L)]
      exact hb
  have hW (i : ι) : Summable (W i) := summable_pairWeight_row D L k i
  have hWsum : Summable (fun i => ∑' j, W i j) := summable_pairWeight_outer D (by omega)
  have hE (i : ι) : Summable (E i) := (hW i).of_nonneg_of_le (hE₀ i) (hE₁ i)
  have hEsum : Summable (fun i => ∑' j, E i j) :=
    hWsum.of_nonneg_of_le (fun i => tsum_nonneg (hE₀ i))
      (fun i => (hE i).tsum_le_tsum (hE₁ i) (hW i))
  have hX : Summable (Function.uncurry X) := by
    apply (summable_prod_of_nonneg (fun ij => pairWeight_nonneg D' L a ij.1 ij.2)).mpr
    exact ⟨summable_pairWeight_row D' L a, summable_pairWeight_outer D' (by omega)⟩
  have hXt := (summable_prod_of_nonneg (fun ij => pairWeight_nonneg D' L a ij.2 ij.1)).mp
    (hX.comp_injective (Equiv.prodComm ι ι).injective)
  have hcompare :
      (∑' i, ∑' j, E i j) ≤ b * ∑' i, ∑' j, X i j := by
    rw [← hX.tsum_comm, ← tsum_mul_left]
    apply hEsum.tsum_le_tsum _ (hXt.2.mul_left b)
    intro i
    rw [← tsum_mul_left]
    exact (hE i).tsum_le_tsum (hE' i) ((hXt.1 i).mul_left b)
  have hdiff : D.ratio L Z k - clippedRatioEval D L d s Z (fun x => x ^ n) =
      (∑' i, ∑' j, E i j) / Z := ratio_sub_clippedRatioEval_eq_pairDefect D hfit Z
  dsimp only
  change 0 ≤ D.ratio L Z k - _ ∧ D.ratio L Z k - _ ≤ b * D'.ratio L Z a
  rw [hdiff]
  constructor
  · exact div_nonneg (tsum_nonneg (fun i => tsum_nonneg (hE₀ i))) hZ.le
  · simpa only [X, SpectralPairData.ratio, SpectralPairData.numer, tsum_pairWeight_row, mul_div_assoc]
      using div_le_div_of_nonneg_right hcompare hZ.le

#print axioms ratio_sub_clippedRatioEval_bounds

omit [DecidableEq ι] in
/-- The positive signed window is exactly the evaluation of its
positive-part test at the clipped points with the initial marked weights. -/
theorem fourOffsetWindow_eq_clippedRatioEval {L d s : ℕ} (hfit : d + 3 * s + 2 ≤ L)
    {Z q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) :
    fourOffsetWindow D L d s Z q =
      clippedRatioEval D L d s Z (fun x => max 0 ((x ^ 2 - q ^ (2 * s)) * (1 - x))) := by
  unfold fourOffsetWindow clippedRatioEval
  congr 1
  apply tsum_congr
  intro i
  apply tsum_congr
  intro j
  by_cases hi : D.ρ i = 0
  · have hz (k : ℕ) (hk : L - k ≠ 0) : pairWeight D L k i j = 0 := by
      simp [pairWeight, hi, zero_pow hk]
    simp [fourOffsetPairExcess, hz d (by omega), hz (d + s) (by omega),
      hz (d + 2 * s) (by omega), hz (d + 3 * s) (by omega)]
  rw [fourOffsetPairExcess_eq D hfit q hi, mul_assoc]
  let x := (D.ρ j / D.ρ i) ^ s
  rw [show 2 * s = s * 2 by omega, pow_mul, pow_mul]
  change max 0 (pairWeight D L d i j * ((x ^ 2 - (q ^ s) ^ 2) * (1 - x))) =
    pairWeight D L d i j * max 0 (((min 1 x) ^ 2 - (q ^ s) ^ 2) * (1 - min 1 x))
  rw [show max 0 (pairWeight D L d i j * ((x ^ 2 - (q ^ s) ^ 2) * (1 - x))) =
      pairWeight D L d i j * max 0 ((x ^ 2 - (q ^ s) ^ 2) * (1 - x)) by
    rw [mul_max_of_nonneg _ _ (pairWeight_nonneg D L d i j), mul_zero]]
  by_cases hx : x ≤ 1
  · rw [min_eq_right hx]
  · have hx₁ := le_of_not_ge hx
    have hqle : q ^ s ≤ x := (pow_le_one₀ hq hq₁).trans hx₁
    have hnonpos : (x ^ 2 - (q ^ s) ^ 2) * (1 - x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (pow_le_pow_left₀ (pow_nonneg hq _) hqle _))
        (sub_nonpos.mpr hx₁)
    simp [min_eq_left hx₁, max_eq_left hnonpos]

#print axioms fourOffsetWindow_eq_clippedRatioEval

private def bothExcitedWeight (L k : ℕ) (i j : ι) : ℝ :=
  if i = D.i₀ ∨ j = D.i₀ then 0 else pairWeight D L k i j

private theorem summable_bothExcitedWeight_row (L k : ℕ) (i : ι) :
    Summable (bothExcitedWeight D L k i) := by
  change Summable (fun j => bothExcitedWeight D L k i j)
  simpa only [bothExcitedWeight, pairWeight, mul_ite, mul_zero] using
    (summable_bss_row D k i).mul_left (D.ρ i ^ (L - k))

private theorem tsum_bothExcitedWeight_row (L k : ℕ) (i : ι) :
    ∑' j, bothExcitedWeight D L k i j =
      if i = D.i₀ then 0 else D.ρ i ^ (L - k) * D.exRow k i := by
  by_cases hi : i = D.i₀
  · simp [bothExcitedWeight, hi]
  · simp only [if_neg hi, SpectralPairData.exRow]
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    by_cases hj : j = D.i₀ <;> simp [bothExcitedWeight, pairWeight, hi, hj]

/-- Low incoming and low outgoing coefficients left after charging a
soft excited transition to one additional incoming cooling stride. -/
def jointSoftThermalWeight (L d : ℕ) (q : ℝ) (i j : ι) : ℝ :=
  if q * D.ρ i < D.ρ j ∧ D.ρ j < D.ρ i ^ 2 then bothExcitedWeight D L d i j else 0

/-- A surviving term has incoming energy below the tested rate and
outgoing energy below twice that rate, in transfer coordinates. -/
theorem jointSoftThermalWeight_eq_zero_of_off_jointBand {L d : ℕ} {q : ℝ}
    (hq : 0 ≤ q) {i j : ι} (hout : ¬ (q < D.ρ i ∧ q ^ 2 < D.ρ j)) :
    jointSoftThermalWeight D L d q i j = 0 := by
  unfold jointSoftThermalWeight
  apply if_neg
  rintro ⟨hij, hj⟩
  have hi : 0 < D.ρ i := by
    by_contra! h
    have hzero : D.ρ i = 0 := le_antisymm h (D.ρ_nonneg i)
    simp only [hzero, mul_zero, zero_pow (by decide : 2 ≠ 0)] at hij hj
    linarith
  have hqi : q < D.ρ i := by
    apply lt_of_mul_lt_mul_right (hij.trans ?_) hi.le
    simpa only [pow_two] using hj
  have hqj : q ^ 2 < D.ρ j := by
    calc
      q ^ 2 = q * q := pow_two _
      _ ≤ q * D.ρ i := mul_le_mul_of_nonneg_left hqi.le hq
      _ < D.ρ j := hij
  exact hout ⟨hqi, hqj⟩

private theorem thermalPositive_le_cooling_add_joint {L d s : ℕ}
    (hfit : d + 3*s + 2 ≤ L) {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) (i j : ι) :
    (if i = D.i₀ ∨ j = D.i₀ then 0 else max 0 (fourOffsetPairExcess D L d s q i j)) ≤
      (1-q^(2*s)) *
        ((1-D.ρ i ^ s) * bothExcitedWeight D L d i j +
          (1-q^s) * jointSoftThermalWeight D L d q i j) := by
  have hq₂ : 0 ≤ 1-q^(2*s) := sub_nonneg.mpr (pow_le_one₀ hq hq₁)
  have hqs : 0 ≤ 1-q^s := sub_nonneg.mpr (pow_le_one₀ hq hq₁)
  have hi₁ : 0 ≤ 1-D.ρ i ^ s := sub_nonneg.mpr (D.pow_le_one' i s)
  by_cases hE : i = D.i₀ ∨ j = D.i₀
  · simp [hE, jointSoftThermalWeight, bothExcitedWeight]
  simp only [hE, if_false, bothExcitedWeight]
  have hW := pairWeight_nonneg D L d i j
  have hJ : 0 ≤ jointSoftThermalWeight D L d q i j := by
    unfold jointSoftThermalWeight
    split_ifs <;> simp [bothExcitedWeight, hE, hW]
  by_cases hw : q * D.ρ i < D.ρ j ∧ D.ρ j < D.ρ i
  · have hip : 0 < D.ρ i := (D.ρ_nonneg j).trans_lt hw.2
    let r := D.ρ j / D.ρ i
    have hr₀ : 0 ≤ r := div_nonneg (D.ρ_nonneg j) hip.le
    have hr₁ : r ≤ 1 := (div_le_one hip).mpr hw.2.le
    have hqr : q ≤ r := (le_div_iff₀ hip).mpr hw.1.le
    have ha : 0 ≤ r^(2*s)-q^(2*s) :=
      sub_nonneg.mpr (pow_le_pow_left₀ hq hqr _)
    have ha' : r^(2*s)-q^(2*s) ≤ 1-q^(2*s) := by
      gcongr
      exact pow_le_one₀ hr₀ hr₁
    have hb : 0 ≤ 1-r^s := sub_nonneg.mpr (pow_le_one₀ hr₀ hr₁)
    rw [fourOffsetPairExcess_eq D hfit q hip.ne']
    change max 0 (pairWeight D L d i j * (r^(2*s)-q^(2*s)) * (1-r^s)) ≤ _
    rw [max_eq_right (mul_nonneg (mul_nonneg hW ha) hb)]
    have hmain : pairWeight D L d i j * (r^(2*s)-q^(2*s)) * (1-r^s) ≤
        (1-q^(2*s)) * ((1-r^s) * pairWeight D L d i j) := by
      calc
        _ ≤ pairWeight D L d i j * (1-q^(2*s)) * (1-r^s) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha' hW) hb
        _ = _ := by ring
    apply hmain.trans
    apply mul_le_mul_of_nonneg_left _ hq₂
    by_cases hrelative : D.ρ i ^ 2 ≤ D.ρ j
    · have hir : D.ρ i ≤ r := (le_div_iff₀ hip).mpr (by simpa [pow_two] using hrelative)
      have hd := sub_le_sub_left (pow_le_pow_left₀ (D.ρ_nonneg i) hir s) 1
      exact (mul_le_mul_of_nonneg_right hd hW).trans
        (le_add_of_nonneg_right (mul_nonneg hqs hJ))
    · rw [jointSoftThermalWeight, if_pos ⟨hw.1, lt_of_not_ge hrelative⟩]
      simp only [bothExcitedWeight, hE, if_false]
      have hd := sub_le_sub_left (pow_le_pow_left₀ hq hqr s) 1
      exact (mul_le_mul_of_nonneg_right hd hW).trans
        (le_add_of_nonneg_left (mul_nonneg hi₁ hW))
  · rw [max_eq_left (fourOffsetPairExcess_nonpos_of_off_window D hfit hq hq₁ hw)]
    exact mul_nonneg hq₂ (add_nonneg (mul_nonneg hi₁ hW) (mul_nonneg hqs hJ))

/-- A same-mark signed four-offset thermal upper bound. The only extra
thermal measurement is the incoming cooling of the excited-pair return.
The remaining compression has both energies below explicit physical caps. -/
theorem thermalFourOffsetPositive_le_incomingCooling_add_joint {L d s : ℕ}
    (hfit : d + 3*s + 2 ≤ L) {Z q : ℝ} (hZ : 0 ≤ Z) (hq : 0 ≤ q) (hq₁ : q ≤ 1) :
    (∑' i, ∑' j, if i = D.i₀ ∨ j = D.i₀ then 0 else
      max 0 (fourOffsetPairExcess D L d s q i j)) / Z ≤
    (1-q^(2*s)) * (((D.bss (L-d) d - D.bss (L+s-d) d) / Z) +
      (1-q^s) * ((∑' i, ∑' j, jointSoftThermalWeight D L d q i j) / Z)) := by
  let E i j := if i = D.i₀ ∨ j = D.i₀ then 0 else max 0 (fourOffsetPairExcess D L d s q i j)
  let V i j := (1-D.ρ i ^ s) * bothExcitedWeight D L d i j
  let T := jointSoftThermalWeight D L d q
  let W := pairWeight D L d
  have hWrow (i : ι) := summable_pairWeight_row D L d i
  have hWouter := summable_pairWeight_outer D (by omega : 2 ≤ L-d)
  have hB (i j : ι) : 0 ≤ bothExcitedWeight D L d i j ∧ bothExcitedWeight D L d i j ≤ W i j := by
    unfold bothExcitedWeight W
    split_ifs <;> simp [pairWeight_nonneg]
  have hE (i j : ι) : 0 ≤ E i j ∧ E i j ≤ W i j := by
    unfold E
    split_ifs
    · exact ⟨le_rfl, pairWeight_nonneg D L d i j⟩
    · exact ⟨le_max_left _ _, fourOffsetPositive_le_pairWeight D hfit hq hq₁ i j⟩
  have hV (i j : ι) : 0 ≤ V i j ∧ V i j ≤ W i j := by
    have hρ : 0 ≤ 1-D.ρ i ^ s := sub_nonneg.mpr (D.pow_le_one' i s)
    exact ⟨mul_nonneg hρ (hB i j).1, (mul_le_of_le_one_left (hB i j).1
      (sub_le_self _ (D.pow_nonneg' i s))).trans (hB i j).2⟩
  have hT (i j : ι) : 0 ≤ T i j ∧ T i j ≤ W i j := by
    unfold T jointSoftThermalWeight
    split_ifs
    · exact hB i j
    · exact ⟨le_rfl, pairWeight_nonneg D L d i j⟩
  have hsum (G : ι → ι → ℝ) (hG : ∀ i j, 0 ≤ G i j ∧ G i j ≤ W i j) :
      (∀ i, Summable (G i)) ∧ Summable (fun i => ∑' j, G i j) := by
    have hrow (i : ι) := (hWrow i).of_nonneg_of_le (fun j => (hG i j).1)
      (fun j => (hG i j).2)
    refine ⟨hrow, hWouter.of_nonneg_of_le (fun i => tsum_nonneg fun j => (hG i j).1) ?_⟩
    intro i
    exact (hrow i).tsum_le_tsum (fun j => (hG i j).2) (hWrow i)
  obtain ⟨hEr, hEo⟩ := hsum E hE
  obtain ⟨hVr, hVo⟩ := hsum V hV
  obtain ⟨hTr, hTo⟩ := hsum T hT
  have hrow (i : ι) : (∑' j, E i j) ≤
      (1-q^(2*s)) * ((∑' j, V i j) + (1-q^s) * ∑' j, T i j) := by
    have h := (hEr i).tsum_le_tsum (thermalPositive_le_cooling_add_joint D hfit hq hq₁ i)
      (((hVr i).add ((hTr i).mul_left (1-q^s))).mul_left (1-q^(2*s)))
    change (∑' j, E i j) ≤ ∑' j, (1-q^(2*s)) * (V i j + (1-q^s) * T i j) at h
    rw [tsum_mul_left, (hVr i).tsum_add ((hTr i).mul_left _)] at h
    simpa only [V, tsum_mul_left] using h
  have hAll := hEo.tsum_le_tsum hrow ((hVo.add (hTo.mul_left (1-q^s))).mul_left (1-q^(2*s)))
  rw [tsum_mul_left, Summable.tsum_add hVo (hTo.mul_left _), tsum_mul_left] at hAll
  have hVsum : (∑' i, ∑' j, V i j) = D.bss (L-d) d - D.bss (L+s-d) d := by
    have hL := summable_bss_outer D (k := d) (show 2 ≤ L-d by omega)
    have hLs := summable_bss_outer D (k := d) (show 2 ≤ L+s-d by omega)
    unfold SpectralPairData.bss
    rw [← hL.tsum_sub hLs]
    apply tsum_congr
    intro i
    rw [show (∑' j, V i j) = (1-D.ρ i^s) * (∑' j, bothExcitedWeight D L d i j) by
      exact tsum_mul_left]
    rw [tsum_bothExcitedWeight_row]
    by_cases hi : i = D.i₀
    · simp [hi]
    · simp only [if_neg hi]
      rw [show L+s-d = L-d+s by omega, pow_add]
      ring
  rw [hVsum] at hAll
  simpa only [T, E, add_div, mul_div_assoc] using div_le_div_of_nonneg_right hAll hZ

#print axioms jointSoftThermalWeight_eq_zero_of_off_jointBand
#print axioms thermalFourOffsetPositive_le_incomingCooling_add_joint

/-- The signed excited-pair contrast is the positive term bounded above,
minus the exact hard and backward margins. All terms share the same
partition. In particular, the cooling bound need not discard the margin. -/
theorem thermalFourOffset_eq_positive_sub_negative {L d s : ℕ}
    (hfit : d + 3*s + 2 ≤ L) {Z q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) :
    ((D.bss (L-(d+2*s)) (d+2*s) - D.bss (L-(d+3*s)) (d+3*s)) -
      q^(2*s) * (D.bss (L-d) d - D.bss (L-(d+s)) (d+s))) / Z =
      (∑' i, ∑' j, if i = D.i₀ ∨ j = D.i₀ then 0 else
        max 0 (fourOffsetPairExcess D L d s q i j)) / Z -
      (∑' i, ∑' j, if i = D.i₀ ∨ j = D.i₀ then 0 else
        max 0 (-fourOffsetPairExcess D L d s q i j)) / Z := by
  let W (k : ℕ) (i j : ι) := bothExcitedWeight D L k i j
  let E i j := if i = D.i₀ ∨ j = D.i₀ then 0 else max 0 (fourOffsetPairExcess D L d s q i j)
  let H i j := if i = D.i₀ ∨ j = D.i₀ then 0 else max 0 (-fourOffsetPairExcess D L d s q i j)
  let R k i := ∑' j, W k i j
  let G k := D.bss (L-k) k
  let C i j := (W (d+2*s) i j - W (d+3*s) i j) - q^(2*s) * (W d i j - W (d+s) i j)
  let A i := (R (d+2*s) i - R (d+3*s) i) - q^(2*s) * (R d i - R (d+s) i)
  have hWr (k : ℕ) (i : ι) : Summable (W k i) := summable_bothExcitedWeight_row D L k i
  have hWo (k : ℕ) (hk : 2 ≤ L-k) : Summable (R k) := by
    simpa only [R, W, tsum_bothExcitedWeight_row] using summable_bss_outer D hk
  have hG (k : ℕ) : (∑' i, R k i) = G k := by
    simp only [R, W, tsum_bothExcitedWeight_row, G, SpectralPairData.bss]
  have hCr (i : ι) : Summable (C i) := ((hWr _ i).sub (hWr _ i)).sub
    (((hWr _ i).sub (hWr _ i)).mul_left _)
  have hA (i : ι) : (∑' j, C i j) = A i := by
    unfold C A R
    rw [Summable.tsum_sub ((hWr _ i).sub (hWr _ i)) (((hWr _ i).sub (hWr _ i)).mul_left _),
      tsum_mul_left, (hWr _ i).tsum_sub (hWr _ i), (hWr _ i).tsum_sub (hWr _ i)]
  have hAo : Summable A := ((hWo _ (by omega)).sub (hWo _ (by omega))).sub
    (((hWo _ (by omega)).sub (hWo _ (by omega))).mul_left _)
  have hAsum : (∑' i, A i) = (G (d+2*s) - G (d+3*s)) -
      q^(2*s) * (G d - G (d+s)) := by
    have h₀ := (hWo d (by omega)).sub (hWo (d+s) (by omega))
    have h₂ := (hWo (d+2*s) (by omega)).sub (hWo (d+3*s) (by omega))
    unfold A
    rw [h₂.tsum_sub (h₀.mul_left _), tsum_mul_left, (hWo _ _).tsum_sub (hWo _ _),
      (hWo _ _).tsum_sub (hWo _ _), hG, hG, hG, hG] <;> omega
  have hEH (i j : ι) : H i j = E i j - C i j := by
    by_cases hi : i = D.i₀ ∨ j = D.i₀
    · simp [H, E, C, W, bothExcitedWeight, hi]
    · simp only [H, E, C, W, bothExcitedWeight, hi, if_false]
      let K := fourOffsetPairExcess D L d s q i j
      change max 0 (-K) = max 0 K - K
      by_cases h : 0 ≤ K
      · rw [max_eq_left (neg_nonpos.mpr h), max_eq_right h, sub_self]
      · rw [max_eq_right (neg_nonneg.mpr (le_of_not_ge h)), max_eq_left (le_of_not_ge h), zero_sub]
  have hE₀ (i j : ι) : 0 ≤ E i j := by
    unfold E
    split_ifs
    · exact le_rfl
    · exact le_max_left _ _
  have hEw (i j : ι) : E i j ≤ pairWeight D L d i j := by
    unfold E
    split_ifs
    · exact pairWeight_nonneg D L d i j
    · exact fourOffsetPositive_le_pairWeight D hfit hq hq₁ i j
  have hEr (i : ι) := (summable_pairWeight_row D L d i).of_nonneg_of_le (hE₀ i) (hEw i)
  have hEo := (summable_pairWeight_outer D (by omega : 2 ≤ L-d)).of_nonneg_of_le
    (fun i => tsum_nonneg (hE₀ i))
    (fun i => (hEr i).tsum_le_tsum (hEw i) (summable_pairWeight_row D L d i))
  have hH (i : ι) : (∑' j, H i j) = (∑' j, E i j) - A i := by
    simp_rw [hEH]
    rw [(hEr i).tsum_sub (hCr i), hA]
  change ((G (d+2*s)-G (d+3*s))-q^(2*s)*(G d-G (d+s))) / Z =
    (∑' i, ∑' j, E i j) / Z - (∑' i, ∑' j, H i j) / Z
  simp_rw [hH]
  rw [hEo.tsum_sub hAo, hAsum]
  simp only [sub_div]
  ring

#print axioms thermalFourOffset_eq_positive_sub_negative

/-- At any reference separation, the positive increment error from excited
states at both ends loses a polynomial factor in the extra separation.
The estimate only uses that normalized transfer eigenvalues belong to `[0,1]`. -/
theorem bss_firstDiff_le_polynomial {L a k s : ℕ} (ha : a ≤ k) (hL : k + s + 2 ≤ L) :
    D.bss (L - k) k - D.bss (L - (k + s)) (k + s) ≤
      ((s : ℝ) / (((k - a : ℕ) : ℝ) + 1)) * D.bss (L - a) a := by
  let c : ℝ := (s : ℝ) / (((k - a : ℕ) : ℝ) + 1)
  have hpair (i j : ι) : bothExcitedWeight D L k i j - bothExcitedWeight D L (k + s) i j ≤
      c * bothExcitedWeight D L a i j := by
    by_cases hij : i = D.i₀ ∨ j = D.i₀
    · simp [bothExcitedWeight, hij]
    · simpa only [bothExcitedWeight, if_neg hij] using
        pairWeight_firstDiff_le_polynomial D ha hL i j
  have hrow (i : ι) := ((summable_bothExcitedWeight_row D L k i).sub
    (summable_bothExcitedWeight_row D L (k + s) i)).tsum_le_tsum (hpair i)
    ((summable_bothExcitedWeight_row D L a i).mul_left c)
  simp only [Summable.tsum_sub (summable_bothExcitedWeight_row D L k _)
    (summable_bothExcitedWeight_row D L (k + s) _), tsum_mul_left, tsum_bothExcitedWeight_row] at hrow
  have hk := summable_bss_outer D (show 2 ≤ L - k by omega)
  have hks := summable_bss_outer D (show 2 ≤ L - (k + s) by omega)
  have ha' := summable_bss_outer D (show 2 ≤ L - a by omega)
  have hsum := (hk.sub hks).tsum_le_tsum hrow (ha'.mul_left c)
  rw [Summable.tsum_sub hk hks, tsum_mul_left] at hsum
  exact hsum

/-- The normalized periodic first difference is bounded by the exact
vacuum-launch difference and a polynomially damped marked thermal reference.
The wrap-around vacuum-arrival term has the opposite sign. -/
theorem ratio_firstDiff_le_vac_add_thermal {L a k s : ℕ} {Z : ℝ} (hZ : 0 < Z)
    (ha : a ≤ k) (hL : k + s + 2 ≤ L) :
    D.ratio L Z k - D.ratio L Z (k + s) ≤
      ((D.b0s k - D.b0s (k + s)) +
        ((s : ℝ) / (((k - a : ℕ) : ℝ) + 1)) * D.bss (L - a) a) / Z := by
  unfold SpectralPairData.ratio
  rw [← sub_div, D.numer_eq_blocks (by omega : 2 ≤ L - k),
    D.numer_eq_blocks (by omega : 2 ≤ L - (k + s))]
  apply div_le_div_of_nonneg_right _ hZ.le
  have hb := D.bs0_anti (by omega : L - (k + s) ≤ L - k)
  linarith [bss_firstDiff_le_polynomial D ha hL]

end Spectral

section Wilson

open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2PhysicalTransferOperatorTrace

variable (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}
  (M : BoundedSlabMark (NovSpatialTorus l) w)

/-- The window estimate on the physical transfer spectrum and the actual
paired real slab mark of the original periodic Wilson law. -/
theorem reflectedMoment_firstDiff_le_window (hl : 3 ≤ l.val)
    (hM : IsSlabGaugeInvariant (NovSpatialTorus l) M) {μ : ℝ} (hμ : 0 ≤ μ)
    (hgap : PhysTransferGap l hβ μ) {k₀ Δ s : ℕ} (hk₀ : 1 ≤ k₀) (hΔ : k₀ ≤ Δ)
    (hL : 2 * w + Δ + s + 2 ≤ l.val) :
    reflectedMoment l M β Δ - reflectedMoment l M β (Δ + s) ≤
      Real.exp (-μ) ^ (Δ - k₀) * reflectedMoment l M β k₀ +
      (1 - Real.exp (-μ) ^ s) *
        transitionWindow (specData l hβ M hM μ hμ hgap) (l.val - 2 * w) k₀
          (normPartition l hβ l.val) := by
  classical
  have hZ := lt_of_lt_of_le zero_lt_one (one_le_normPartition l hβ M hl hM μ hμ hgap)
  rw [reflectedMoment_eq_ratio l hβ M hl hM μ hμ hgap (by omega) (by omega),
    reflectedMoment_eq_ratio l hβ M hl hM μ hμ hgap (by omega) (by omega),
    reflectedMoment_eq_ratio l hβ M hl hM μ hμ hgap (by omega) (by omega)]
  exact ratio_firstDiff_le_window _ hZ hΔ (by omega)

/-- The two transition windows for the real and imaginary components of the
same complex slab mark. -/
def complexTransitionWindow {μ : ℝ} (hμ : 0 ≤ μ)
    (hgap : PhysTransferGap l hβ μ) (F : ComplexSlabMark (NovSpatialTorus l) w) (k₀ : ℕ) : ℝ :=
  transitionWindow (specData l hβ F.rePart F.re_gaugeInvariant μ hμ hgap)
      (l.val - 2 * w) k₀ (normPartition l hβ l.val) +
    transitionWindow (specData l hβ F.imPart F.im_gaugeInvariant μ hμ hgap)
      (l.val - 2 * w) k₀ (normPartition l hβ l.val)

/-- The thermal-window estimate for the exact native complex slab pair
used to read the reflected Wilson insertion word. -/
theorem nativeReflectedComplexSlabPair_firstDiff_le_window (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {μ : ℝ} (hμ : 0 ≤ μ)
    (hgap : PhysTransferGap l hβ μ) {k₀ Δ s : ℕ} (hk₀ : 1 ≤ k₀) (hΔ : k₀ ≤ Δ)
    (hL : 2 * w + Δ + s + 2 ≤ l.val) :
    nativeReflectedComplexSlabPair l β F Δ (by omega) -
        nativeReflectedComplexSlabPair l β F (Δ + s) (by omega) ≤
      Real.exp (-μ) ^ (Δ - k₀) * nativeReflectedComplexSlabPair l β F k₀ (by omega) +
      (1 - Real.exp (-μ) ^ s) * complexTransitionWindow l hβ hμ hgap F k₀ := by
  have hRe := reflectedMoment_firstDiff_le_window l hβ F.rePart hl F.re_gaugeInvariant
    hμ hgap hk₀ hΔ hL
  have hIm := reflectedMoment_firstDiff_le_window l hβ F.imPart hl F.im_gaugeInvariant
    hμ hgap hk₀ hΔ hL
  simp only [nativeReflectedComplexSlabPair_eq_add]
  have hr (M₀ : BoundedSlabMark (NovSpatialTorus l) w) (d : ℕ) (hd : w + d + w < l.val) :
      reflectedMoment l M₀ β d = nativeReflectedSlabPair l β M₀ d hd :=
    reflectedMoment_eq_native l β M₀ d hd
  rw [hr _ _ (by omega), hr _ _ (by omega), hr _ _ (by omega)] at hRe hIm
  unfold complexTransitionWindow
  linarith

private theorem physTransferGap_zero : PhysTransferGap l hβ 0 := by
  unfold PhysTransferGap
  simpa using (physTransferOpL2_spectral (NovSpatialTorus l) hβ).2.2.1 (show 0 ≤ (1 : ℕ) by omega)

/-- Physical mark coefficients with the trivial unit cap on normalized
transfer eigenvalues. No positive spectral-gap hypothesis is required. -/
def unitCapSpecData (hM : IsSlabGaugeInvariant (NovSpatialTorus l) M) :
    SpectralPairData (physPosIdx (NovSpatialTorus l) hβ) :=
  specData l hβ M hM 0 le_rfl (physTransferGap_zero l hβ)

/-- On the literal complex Wilson mark, preserve the signed hard and
backward thermal contributions while charging positive excited pairs to
one incoming cooling stride and a joint low-energy compression. -/
theorem nativeComplexSlab_signedThermalFourOffset_le_incomingCooling_add_joint
    (F : ComplexSlabMark (NovSpatialTorus l) w) {d s : ℕ}
    (hfit : 2*w + d + 3*s + 2 ≤ l.val) {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) :
    let L := l.val-2*w
    let Z := normPartition l hβ l.val
    let re := unitCapSpecData l hβ F.rePart F.re_gaugeInvariant
    let im := unitCapSpecData l hβ F.imPart F.im_gaugeInvariant
    let B (D : SpectralPairData (physPosIdx (NovSpatialTorus l) hβ)) (k : ℕ) :=
      D.bss (L-k) k / Z
    let signed (D : SpectralPairData (physPosIdx (NovSpatialTorus l) hβ)) :=
      B D (d+2*s) - B D (d+3*s) - q^(2*s) * (B D d - B D (d+s))
    let hard (D : SpectralPairData (physPosIdx (NovSpatialTorus l) hβ)) :=
      (∑' i, ∑' j, if i = D.i₀ ∨ j = D.i₀ then 0 else
        max 0 (-fourOffsetPairExcess D L d s q i j)) / Z
    let cooling (D : SpectralPairData (physPosIdx (NovSpatialTorus l) hβ)) :=
      (D.bss (L-d) d - D.bss (L+s-d) d) / Z
    let joint (D : SpectralPairData (physPosIdx (NovSpatialTorus l) hβ)) :=
      (∑' i, ∑' j, jointSoftThermalWeight D L d q i j) / Z
    signed re + signed im ≤
      (1-q^(2*s)) * (cooling re + cooling im + (1-q^s) * (joint re + joint im)) -
        (hard re + hard im) := by
  intro L Z re im B signed hard cooling joint
  have hL : d + 3*s + 2 ≤ L := by dsimp only [L]; omega
  have hZ : 0 ≤ Z := tsum_nonneg (fun i => re.pow_nonneg' i _)
  have h (D : SpectralPairData (physPosIdx (NovSpatialTorus l) hβ)) :
      signed D ≤ (1-q^(2*s)) * (cooling D + (1-q^s) * joint D) - hard D := by
    have hs := thermalFourOffset_eq_positive_sub_negative D hL (Z := Z) hq hq₁
    have hb := thermalFourOffsetPositive_le_incomingCooling_add_joint D hL hZ hq hq₁
    dsimp only [signed, B, hard, cooling, joint]
    simp only [sub_div, mul_div_assoc] at hs
    linarith only [hs, hb]
  linarith only [h re, h im]

#print axioms nativeComplexSlab_signedThermalFourOffset_le_incomingCooling_add_joint

/-- Only positive excess from soft forward transitions contributes to this
bound on the original finite Wilson cylinder. The real and imaginary parts
of the mark share its original partition. -/
def complexFourOffsetWindow (F : ComplexSlabMark (NovSpatialTorus l) w)
    (d s : ℕ) (q : ℝ) : ℝ :=
  fourOffsetWindow (unitCapSpecData l hβ F.rePart F.re_gaugeInvariant)
      (l.val - 2 * w) d s (normPartition l hβ l.val) q +
    fourOffsetWindow (unitCapSpecData l hβ F.imPart F.im_gaugeInvariant)
      (l.val - 2 * w) d s (normPartition l hβ l.val) q

private theorem reflectedMoment_fourOffset_le_window (hl : 3 ≤ l.val)
    (hM : IsSlabGaugeInvariant (NovSpatialTorus l) M) {d s : ℕ} (hd : 1 ≤ d)
    (hfit : 2 * w + d + 3 * s + 2 ≤ l.val) {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) :
    let R := fun k => reflectedMoment l M β k
    (R (d + 2 * s) - R (d + 3 * s)) - q ^ (2 * s) * (R d - R (d + s)) ≤
      fourOffsetWindow (unitCapSpecData l hβ M hM)
        (l.val - 2 * w) d s (normPartition l hβ l.val) q := by
  let hgap := physTransferGap_zero l hβ
  dsimp only [unitCapSpecData]
  have hZ := zero_lt_one.trans_le (one_le_normPartition l hβ M hl hM 0 le_rfl hgap)
  rw [reflectedMoment_eq_ratio l hβ M hl hM 0 le_rfl hgap (by omega) (by omega),
    reflectedMoment_eq_ratio l hβ M hl hM 0 le_rfl hgap (by omega) (by omega),
    reflectedMoment_eq_ratio l hβ M hl hM 0 le_rfl hgap hd (by omega),
    reflectedMoment_eq_ratio l hβ M hl hM 0 le_rfl hgap (by omega) (by omega)]
  exact ratio_fourOffset_le_window _ (by omega) hZ hq hq₁

theorem nativeComplexSlabRay_fourOffset_le_window (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {d s : ℕ}
    (hd : 1 ≤ d) (hfit : 2 * w + d + 3 * s + 2 ≤ l.val) {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) :
    (nativeComplexSlabRay l β F d s 2 - nativeComplexSlabRay l β F d s 3) -
      q ^ (2 * s) * (nativeComplexSlabRay l β F d s 0 - nativeComplexSlabRay l β F d s 1) ≤
      complexFourOffsetWindow l hβ F d s q := by
  have hRe := reflectedMoment_fourOffset_le_window l hβ F.rePart hl F.re_gaugeInvariant hd hfit hq hq₁
  have hIm := reflectedMoment_fourOffset_le_window l hβ F.imPart hl F.im_gaugeInvariant hd hfit hq hq₁
  dsimp only at hRe hIm
  have hr (M₀ : BoundedSlabMark (NovSpatialTorus l) w) (k : ℕ) (hk : w + k + w < l.val) :
      reflectedMoment l M₀ β k = nativeReflectedSlabPair l β M₀ k hk :=
    reflectedMoment_eq_native l β M₀ k hk
  rw [hr _ _ (by omega), hr _ _ (by omega), hr _ _ (by omega), hr _ _ (by omega)] at hRe hIm
  simp only [nativeComplexSlabRay, zero_mul, one_mul, add_zero,
    dif_pos (show w + d + w < l.val by omega),
    dif_pos (show w + (d + s) + w < l.val by omega),
    dif_pos (show w + (d + 2 * s) + w < l.val by omega),
    dif_pos (show w + (d + 3 * s) + w < l.val by omega),
    nativeReflectedComplexSlabPair_eq_add, complexFourOffsetWindow]
  linarith only [hRe, hIm]

#print axioms nativeComplexSlabRay_fourOffset_le_window

include hβ in
private theorem nativeComplexSlabRay_fourOffset_le_quadratic_returns (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {d s : ℕ}
    (hd : 1 ≤ d) (hfit : 2*w + d + 3*s + 2 ≤ l.val)
    {q c K extra : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (hMajorant : ∀ x : ℝ, 0 ≤ x →
      max 0 ((x^2 - (q^s)^2) * (1 - x)) ≤ K * ((x - c)^2 + extra)) :
    let R := nativeComplexSlabRay l β F d s
    (R 2 - R 3) - q^(2*s) * (R 0 - R 1) ≤
      K * (R 2 - 2*c * R 1 + (c^2 + extra) * R 0) := by
  have hgap := physTransferGap_zero l hβ
  have hcenter (A : BoundedSlabMark (NovSpatialTorus l) w)
      (hA : IsSlabGaugeInvariant (NovSpatialTorus l) A) :
      fourOffsetWindow (unitCapSpecData l hβ A hA) (l.val-2*w) d s
          (normPartition l hβ l.val) q ≤
        K * (nativeReflectedSlabPair l β A (d+2*s) (by omega) -
          2*c * nativeReflectedSlabPair l β A (d+s) (by omega) +
          (c^2 + extra) * nativeReflectedSlabPair l β A d (by omega)) := by
    have hZ := zero_lt_one.trans_le (one_le_normPartition l hβ A hl hA 0 le_rfl hgap)
    have h := fourOffsetWindow_le_quadratic_ratio (unitCapSpecData l hβ A hA)
      (L := l.val-2*w) (d := d) (s := s) (by omega) hZ hq hq₁ hMajorant
    dsimp only [unitCapSpecData] at h
    rw [← reflectedMoment_eq_ratio l hβ A hl hA 0 le_rfl hgap (by omega : 1 ≤ d+2*s) (by omega),
      ← reflectedMoment_eq_ratio l hβ A hl hA 0 le_rfl hgap (by omega : 1 ≤ d+s) (by omega),
      ← reflectedMoment_eq_ratio l hβ A hl hA 0 le_rfl hgap hd (by omega)] at h
    simpa only [unitCapSpecData, reflectedMoment_eq_native l β A _ (by omega : w+(d+2*s)+w < l.val),
      reflectedMoment_eq_native l β A _ (by omega : w+(d+s)+w < l.val),
      reflectedMoment_eq_native l β A _ (by omega : w+d+w < l.val)] using h
  have h := nativeComplexSlabRay_fourOffset_le_window l hβ hl F hd hfit hq hq₁
  refine h.trans ?_
  simp only [complexFourOffsetWindow, nativeComplexSlabRay, zero_mul, one_mul, add_zero,
    dif_pos (show w+d+w < l.val by omega),
    dif_pos (show w+(d+s)+w < l.val by omega),
    dif_pos (show w+(d+2*s)+w < l.val by omega), nativeReflectedComplexSlabPair_eq_add]
  have hRe := hcenter F.rePart F.re_gaugeInvariant
  have hIm := hcenter F.imPart F.im_gaugeInvariant
  exact (add_le_add hRe hIm).trans_eq (by ring)

include hβ in
/-- Bound the native periodic four-offset excess by a centered quadratic
form of its own first three returns. The bound uses one mark orientation,
one fitted stride and the original cylinder normalization at every offset. -/
theorem nativeComplexSlabRay_fourOffset_le_centered_returns (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {d s : ℕ}
    (hd : 1 ≤ d) (hfit : 2*w + d + 3*s + 2 ≤ l.val)
    {q c : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hc : c < q^s) :
    let R := nativeComplexSlabRay l β F d s
    (R 2 - R 3) - q^(2*s) * (R 0 - R 1) ≤
      ((1 - (q^s)^2) / (4 * (q^s - c))) * (R 2 - 2*c * R 1 + c^2 * R 0) := by
  simpa only [add_zero] using nativeComplexSlabRay_fourOffset_le_quadratic_returns
    l hβ hl F hd hfit (c := c) (extra := 0) hq hq₁
    (fun x hx => by simpa only [add_zero] using
      fourOffset_pos_le_centered_square hx (pow_nonneg hq s) (pow_le_one₀ hq hq₁) hc)

include hβ in
/-- The three-return bound centered at ratio one, with a positive tolerance.
An offset-independent component contributes only a term proportional to the tolerance. -/
theorem nativeComplexSlabRay_fourOffset_le_unit_centered_returns (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {d s : ℕ}
    (hd : 1 ≤ d) (hfit : 2*w + d + 3*s + 2 ≤ l.val)
    {q δ : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hδ : 0 < δ) :
    let R := nativeComplexSlabRay l β F d s
    (R 2 - R 3) - q^(2*s) * (R 0 - R 1) ≤
      ((1 - (q^s)^2) / (2 * δ)) * (R 2 - 2 * R 1 + (1 + δ^2) * R 0) := by
  simpa only [one_pow, mul_one] using nativeComplexSlabRay_fourOffset_le_quadratic_returns
    l hβ hl F hd hfit (c := 1) (extra := δ^2) hq hq₁
    (fun x hx => fourOffset_pos_le_unit_centered_square hx (pow_nonneg hq s)
      (pow_le_one₀ hq hq₁) hδ)

#print axioms nativeComplexSlabRay_fourOffset_le_unit_centered_returns

include hβ in
/-- The exact scalar slack for a fixed coefficient of the raw second
difference bounds the signed excess on the original native Wilson ray.
An offset-independent return contributes only through the additive slack. -/
theorem nativeComplexSlabRay_fourOffset_le_sharp_secondDiff (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {d s : ℕ}
    (hd : 1 ≤ d) (hfit : 2*w + d + 3*s + 2 ≤ l.val)
    {q κ : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hκ : 0 < κ) :
    let R := nativeComplexSlabRay l β F d s
    (R 2 - R 3) - q^(2*s) * (R 0 - R 1) ≤
      fourOffsetSharpSlack (q^s) κ * R 0 + κ * (R 2 - 2 * R 1 + R 0) := by
  let A := fourOffsetSharpSlack (q^s) κ
  have hcoef : κ * (A / κ) = A := by field_simp
  have hMajorant (x : ℝ) (hx : 0 ≤ x) :
      max 0 ((x^2 - (q^s)^2) * (1 - x)) ≤ κ * ((x - 1)^2 + A/κ) := by
    have h := (fourOffsetSharpSlack_isLeast (pow_nonneg hq s) (pow_le_one₀ hq hq₁) hκ.le).1 x hx
    calc
      _ ≤ A + κ * (1-x)^2 := h
      _ = _ := by rw [mul_add, hcoef]; ring
  let R := nativeComplexSlabRay l β F d s
  have h := nativeComplexSlabRay_fourOffset_le_quadratic_returns l hβ hl F hd hfit
    (c := 1) (K := κ) (extra := A/κ) hq hq₁ hMajorant
  calc
    (R 2 - R 3) - q^(2*s) * (R 0 - R 1) ≤
        κ * (R 2 - 2 * R 1 + (1 + A/κ) * R 0) := by simpa only [one_pow, mul_one] using h
    _ = _ := by
      rw [add_mul, one_mul, ← add_assoc, mul_add, ← mul_assoc, hcoef]
      ring

#print axioms nativeComplexSlabRay_fourOffset_le_sharp_secondDiff

#print axioms nativeComplexSlabRay_fourOffset_le_centered_returns

/-- The two interior sums use the original complex mark and partition. -/
def complexFourOffsetInteriorWindow (F : ComplexSlabMark (NovSpatialTorus l) w)
    (d s : ℕ) (q ε : ℝ) : ℝ :=
  fourOffsetInteriorWindow (unitCapSpecData l hβ F.rePart F.re_gaugeInvariant)
      (l.val - 2 * w) d s (normPartition l hβ l.val) q ε +
    fourOffsetInteriorWindow (unitCapSpecData l hβ F.imPart F.im_gaugeInvariant)
      (l.val - 2 * w) d s (normPartition l hβ l.val) q ε

/-- Both edges of the soft forward window are paid for by one initial
native return. The coefficient is independent of volume and stride. -/
theorem complexFourOffsetWindow_le_edge_add_interior (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {d s : ℕ} (hd : 1 ≤ d)
    (hfit : 2 * w + d + 3 * s + 2 ≤ l.val) {q ε : ℝ}
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hε : 0 ≤ ε) :
    complexFourOffsetWindow l hβ F d s q ≤
      ε * nativeComplexSlabRay l β F d s 0 +
        complexFourOffsetInteriorWindow l hβ F d s q ε := by
  let hgap := physTransferGap_zero l hβ
  have hReZ := zero_lt_one.trans_le (one_le_normPartition l hβ F.rePart hl
    F.re_gaugeInvariant 0 le_rfl hgap)
  have hImZ := zero_lt_one.trans_le (one_le_normPartition l hβ F.imPart hl
    F.im_gaugeInvariant 0 le_rfl hgap)
  have hRe := fourOffsetWindow_le_edge_add_interior
    (unitCapSpecData l hβ F.rePart F.re_gaugeInvariant) (L := l.val - 2 * w)
    (d := d) (s := s) (by omega) hReZ hq hq₁ hε
  have hIm := fourOffsetWindow_le_edge_add_interior
    (unitCapSpecData l hβ F.imPart F.im_gaugeInvariant) (L := l.val - 2 * w)
    (d := d) (s := s) (by omega) hImZ hq hq₁ hε
  dsimp only [unitCapSpecData] at hRe hIm
  rw [← reflectedMoment_eq_ratio l hβ F.rePart hl F.re_gaugeInvariant 0 le_rfl hgap
      hd (by omega), reflectedMoment_eq_native l β F.rePart _ (by omega)] at hRe
  rw [← reflectedMoment_eq_ratio l hβ F.imPart hl F.im_gaugeInvariant 0 le_rfl hgap
      hd (by omega), reflectedMoment_eq_native l β F.imPart _ (by omega)] at hIm
  simp only [complexFourOffsetWindow, complexFourOffsetInteriorWindow, nativeComplexSlabRay,
    zero_mul, add_zero, dif_pos (show w + d + w < l.val by omega),
    nativeReflectedComplexSlabPair_eq_add, mul_add, unitCapSpecData]
  exact add_le_add hRe hIm |>.trans_eq (by abel)

#print axioms complexFourOffsetWindow_le_edge_add_interior

theorem reflectedMoment_firstDiff_le_vac_add_thermal (hl : 3 ≤ l.val)
    (hM : IsSlabGaugeInvariant (NovSpatialTorus l) M) {a k s : ℕ} (ha : 1 ≤ a)
    (hak : a ≤ k) (hL : 2 * w + k + s + 2 ≤ l.val) :
    let D := unitCapSpecData l hβ M hM
    reflectedMoment l M β k - reflectedMoment l M β (k + s) ≤
      ((D.b0s k - D.b0s (k + s)) +
        ((s : ℝ) / (((k - a : ℕ) : ℝ) + 1)) * D.bss (l.val - 2 * w - a) a) /
        normPartition l hβ l.val := by
  let hgap := physTransferGap_zero l hβ
  dsimp only [unitCapSpecData]
  have hZ := lt_of_lt_of_le zero_lt_one (one_le_normPartition l hβ M hl hM 0 le_rfl hgap)
  rw [reflectedMoment_eq_ratio l hβ M hl hM 0 le_rfl hgap (by omega) (by omega),
    reflectedMoment_eq_ratio l hβ M hl hM 0 le_rfl hgap (by omega) (by omega)]
  exact ratio_firstDiff_le_vac_add_thermal _ (L := l.val - 2 * w) (s := s) hZ hak (by omega)

/-- The hard forward dissipative contribution of a native complex slab, with
both real components and the physical partition retained. -/
def complexHardForwardDissip (F : ComplexSlabMark (NovSpatialTorus l) w)
    (k s : ℕ) (q : ℝ) : ℝ :=
  hardForwardDissip (unitCapSpecData l hβ F.rePart F.re_gaugeInvariant)
      (l.val - 2 * w) k s (normPartition l hβ l.val) q +
    hardForwardDissip (unitCapSpecData l hβ F.imPart F.im_gaugeInvariant)
      (l.val - 2 * w) k s (normPartition l hβ l.val) q

theorem reflectedMoment_firstDiff_le_soft_add_hard (hl : 3 ≤ l.val)
    (hM : IsSlabGaugeInvariant (NovSpatialTorus l) M) {k s : ℕ} (hk : 1 ≤ k)
    (hL : 2 * w + k + s + 2 ≤ l.val) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    let D := unitCapSpecData l hβ M hM
    reflectedMoment l M β k - reflectedMoment l M β (k+s) ≤
      (1 - q ^ s) * reflectedMoment l M β k +
        hardForwardDissip D (l.val - 2 * w) k s (normPartition l hβ l.val) q := by
  let hgap := physTransferGap_zero l hβ
  dsimp only [unitCapSpecData]
  have hZ := zero_lt_one.trans_le (one_le_normPartition l hβ M hl hM 0 le_rfl hgap)
  rw [reflectedMoment_eq_ratio l hβ M hl hM 0 le_rfl hgap hk (by omega),
    reflectedMoment_eq_ratio l hβ M hl hM 0 le_rfl hgap (by omega) (by omega)]
  exact ratio_firstDiff_le_soft_add_hard _ hZ hq0 hq1 (by omega)

/-- The actual native complex slab gives the same one-order hard-band
estimate at arbitrary width, without assuming a transfer gap. -/
theorem nativeComplexSlabRay_firstDiff_le_soft_add_hard (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {d s r : ℕ}
    (hd : 0 < d) (hL : 2 * w + (d + r * s) + s + 2 ≤ l.val)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    nativeComplexSlabRay l β F d s r - nativeComplexSlabRay l β F d s (r+1) ≤
      (1 - q ^ s) * nativeComplexSlabRay l β F d s r +
        complexHardForwardDissip l hβ F (d+r*s) s q := by
  have hRe := reflectedMoment_firstDiff_le_soft_add_hard l hβ F.rePart hl
    F.re_gaugeInvariant (by omega : 1 ≤ d+r*s) hL hq0 hq1
  have hIm := reflectedMoment_firstDiff_le_soft_add_hard l hβ F.imPart hl
    F.im_gaugeInvariant (by omega : 1 ≤ d+r*s) hL hq0 hq1
  have hnext : d + (r+1)*s = d+r*s+s := by rw [Nat.add_mul, one_mul]; omega
  simp only [nativeComplexSlabRay, hnext, dif_pos (show w+(d+r*s)+w < l.val by omega),
    dif_pos (show w+(d+r*s+s)+w < l.val by omega), nativeReflectedComplexSlabPair_eq_add]
  rw [reflectedMoment_eq_native l β F.rePart _ (by omega),
    reflectedMoment_eq_native l β F.rePart _ (by omega)] at hRe
  rw [reflectedMoment_eq_native l β F.imPart _ (by omega),
    reflectedMoment_eq_native l β F.imPart _ (by omega)] at hIm
  unfold complexHardForwardDissip
  linarith only [hRe, hIm]

/-- The normalized vacuum-launch part of the same periodic complex slab mark.
The partition denominator stays that of the finite periodic Wilson law. -/
def complexVacuumLaunch (F : ComplexSlabMark (NovSpatialTorus l) w) (k : ℕ) : ℝ :=
  ((unitCapSpecData l hβ F.rePart F.re_gaugeInvariant).b0s k +
    (unitCapSpecData l hβ F.imPart F.im_gaugeInvariant).b0s k) / normPartition l hβ l.val

/-- The marked excited-to-excited mass at the positive reference separation,
including the original periodic Wilson partition denominator. -/
def complexThermalReference (F : ComplexSlabMark (NovSpatialTorus l) w) (a : ℕ) : ℝ :=
  ((unitCapSpecData l hβ F.rePart F.re_gaugeInvariant).bss (l.val - 2 * w - a) a +
    (unitCapSpecData l hβ F.imPart F.im_gaugeInvariant).bss (l.val - 2 * w - a) a) /
    normPartition l hβ l.val

/-- Gap-free signed first-difference estimate on the original periodic Wilson
law for a native complex mark. The retained vacuum-launch term contains the
actual marked low energies and the excited thermal budget is polynomially damped. -/
theorem nativeReflectedComplexSlabPair_firstDiff_le_vac_add_thermal (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {a k s : ℕ}
    (ha : 1 ≤ a) (hak : a ≤ k) (hL : 2 * w + k + s + 2 ≤ l.val) :
    nativeReflectedComplexSlabPair l β F k (by omega) -
        nativeReflectedComplexSlabPair l β F (k + s) (by omega) ≤
      complexVacuumLaunch l hβ F k - complexVacuumLaunch l hβ F (k + s) +
        ((s : ℝ) / (((k - a : ℕ) : ℝ) + 1)) * complexThermalReference l hβ F a := by
  have hRe := reflectedMoment_firstDiff_le_vac_add_thermal l hβ F.rePart hl
    F.re_gaugeInvariant ha hak hL
  have hIm := reflectedMoment_firstDiff_le_vac_add_thermal l hβ F.imPart hl
    F.im_gaugeInvariant ha hak hL
  simp only [nativeReflectedComplexSlabPair_eq_add]
  have hr (M₀ : BoundedSlabMark (NovSpatialTorus l) w) (d : ℕ) (hd : w + d + w < l.val) :
      reflectedMoment l M₀ β d = nativeReflectedSlabPair l β M₀ d hd :=
    reflectedMoment_eq_native l β M₀ d hd
  rw [hr _ _ (by omega), hr _ _ (by omega)] at hRe hIm
  unfold complexVacuumLaunch complexThermalReference
  simp only [add_div, sub_div, mul_div_assoc] at hRe hIm ⊢
  linarith

/-- On the same matched slab ray, the thermal contribution is at most the
reference weight divided by the positive translate index. This comparison is
independent of the lattice time stride. -/
theorem nativeComplexSlabRay_firstDiff_le_vac_add_thermal (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {d s r : ℕ}
    (hd : 1 ≤ d) (hr : 0 < r)
    (hL : 2 * w + (d + r * s) + s + 2 ≤ l.val) :
    nativeComplexSlabRay l β F d s r - nativeComplexSlabRay l β F d s (r + 1) ≤
      complexVacuumLaunch l hβ F (d + r * s) -
        complexVacuumLaunch l hβ F (d + (r + 1) * s) +
        (complexThermalReference l hβ F d) / (r : ℝ) := by
  have hnext : d + (r + 1) * s = (d + r * s) + s := by rw [Nat.add_mul, one_mul, Nat.add_assoc]
  have h := nativeReflectedComplexSlabPair_firstDiff_le_vac_add_thermal l hβ hl F
    (a := d) (k := d + r * s) hd (by omega) hL
  have hcoef : (s : ℝ) / (((d + r * s - d : ℕ) : ℝ) + 1) ≤ 1 / (r : ℝ) := by
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    apply (div_le_div_iff₀ (by positivity) hr').2
    simp [Nat.cast_mul]
    nlinarith
  have hpos : 0 ≤ complexThermalReference l hβ F d := by
    unfold complexThermalReference
    have hZ := one_le_normPartition l hβ F.rePart hl F.re_gaugeInvariant 0 le_rfl
      (physTransferGap_zero l hβ)
    exact div_nonneg (add_nonneg (SpectralPairData.bss_nonneg _ _ _)
      (SpectralPairData.bss_nonneg _ _ _)) (by linarith)
  simp only [nativeComplexSlabRay, hnext, dif_pos (show w + (d + r * s) + w < l.val by omega),
    dif_pos (show w + (d + r * s + s) + w < l.val by omega)]
  refine h.trans (add_le_add_right ?_ _)
  calc
    ((s : ℝ) / (((d + r * s - d : ℕ) : ℝ) + 1)) * complexThermalReference l hβ F d ≤
        (1 / (r : ℝ)) * complexThermalReference l hβ F d :=
      mul_le_mul_of_nonneg_right hcoef hpos
    _ = complexThermalReference l hβ F d / (r : ℝ) := by ring

/-- The marked thermal reference is bounded by the actual reference
two-slab moment on the same finite Wilson torus. -/
theorem complexThermalReference_le_native (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {d : ℕ} (hd : 1 ≤ d)
    (hL : 2 * w + d + 2 ≤ l.val) :
    complexThermalReference l hβ F d ≤ nativeReflectedComplexSlabPair l β F d (by omega) := by
  let hgap := physTransferGap_zero l hβ
  have hZ := one_le_normPartition l hβ F.rePart hl F.re_gaugeInvariant 0 le_rfl hgap
  have hb (G : BoundedSlabMark (NovSpatialTorus l) w)
      (hG : IsSlabGaugeInvariant (NovSpatialTorus l) G) :
      (unitCapSpecData l hβ G hG).bss (l.val - 2 * w - d) d / normPartition l hβ l.val ≤
        nativeReflectedSlabPair l β G d (by omega) := by
    rw [← reflectedMoment_eq_native l β G d (by omega),
      reflectedMoment_eq_ratio l hβ G hl hG 0 le_rfl hgap hd (by omega)]
    apply div_le_div_of_nonneg_right _ (by linarith)
    let D := unitCapSpecData l hβ G hG
    change D.bss (l.val - 2 * w - d) d ≤ D.numer (l.val - 2 * w - d) d
    rw [D.numer_eq_blocks (by omega : 2 ≤ l.val - 2 * w - d)]
    linarith [D.vac_nonneg, D.b0s_nonneg d, D.bs0_nonneg (l.val - 2 * w - d)]
  unfold complexThermalReference
  rw [nativeReflectedComplexSlabPair_eq_add, add_div]
  exact add_le_add (hb F.rePart F.re_gaugeInvariant) (hb F.imPart F.im_gaugeInvariant)

/-- A bound in terms of the native ray's own observable reference moment.
It needs no separate bound on an unmarked trace or on a shorter-period mark. -/
theorem nativeComplexSlabRay_firstDiff_le_vac_add_reference (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {d s r : ℕ}
    (hd : 1 ≤ d) (hr : 0 < r) (hL : 2 * w + (d + r * s) + s + 2 ≤ l.val) :
    nativeComplexSlabRay l β F d s r - nativeComplexSlabRay l β F d s (r + 1) ≤
      complexVacuumLaunch l hβ F (d + r * s) -
        complexVacuumLaunch l hβ F (d + (r + 1) * s) +
        nativeComplexSlabRay l β F d s 0 / (r : ℝ) := by
  refine (nativeComplexSlabRay_firstDiff_le_vac_add_thermal l hβ hl F hd hr hL).trans ?_
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hfit : w + d + w < l.val := by omega
  simp only [nativeComplexSlabRay, zero_mul, add_zero, dif_pos hfit]
  exact complexThermalReference_le_native l hβ hl F hd (by omega)

/-- A positive observed drop with a bounded separated return yields a
positive physical band contribution. The threshold is set by the physical
stride bound, so the same threshold is valid over any set of cutoffs that
shares these observed bounds. -/
theorem nativeComplexSlabRay_hardForward_ge_half_of_observed_bounds
    (hl : 3 ≤ l.val) (F : ComplexSlabMark (NovSpatialTorus l) w) {d s r : ℕ}
    (hd : 0 < d) (hL : 2 * w + (d + r * s) + s + 2 ≤ l.val)
    {a τ B δ : ℝ} (ha : 0 < a) (hτ : 0 < τ) (hB : 0 < B) (hδ : 0 < δ)
    (hstep : a * s ≤ τ) (hreturn : nativeComplexSlabRay l β F d s r ≤ B)
    (hdrop : δ ≤ nativeComplexSlabRay l β F d s r - nativeComplexSlabRay l β F d s (r+1)) :
    δ / 2 ≤ complexHardForwardDissip l hβ F (d+r*s) s
      (Real.exp (-(a * (δ / (2 * τ * B))))) := by
  let M := δ / (2 * τ * B)
  let q := Real.exp (-(a * M))
  have hM : 0 < M := div_pos hδ (by positivity)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le hM.le))
  have h := nativeComplexSlabRay_firstDiff_le_soft_add_hard l hβ hl F hd hL hq hq1
  have hfac0 : 0 ≤ 1 - q ^ s := sub_nonneg.mpr (pow_le_one₀ hq hq1)
  have hfac : 1 - q ^ s ≤ τ * M := by
    dsimp only [q]
    rw [← Real.exp_nat_mul]
    have he := Real.add_one_le_exp ((s : ℝ) * -(a * M))
    have hm := mul_le_mul_of_nonneg_right hstep hM.le
    linarith only [he, hm]
  have hsmall : (1 - q ^ s) * nativeComplexSlabRay l β F d s r ≤ δ / 2 := by
    calc
      _ ≤ (1 - q ^ s) * B := mul_le_mul_of_nonneg_left hreturn hfac0
      _ ≤ τ * M * B := mul_le_mul_of_nonneg_right hfac hB.le
      _ = δ / 2 := by dsimp only [M]; field_simp
  linarith only [h, hdrop, hsmall]

/-- The earlier separated return of the same native complex slab bounds its
later high-energy tail in the original reflection order. -/
theorem nativeComplexSlabRay_hardForward_le_earlier
    (hl : 3 ≤ l.val) (F : ComplexSlabMark (NovSpatialTorus l) w) {d s r : ℕ}
    (hd : 0 < d) (hL : 2 * w + (d+r*s) + s + 2 ≤ l.val) {q : ℝ} (hq : 0 ≤ q) :
    complexHardForwardDissip l hβ F (d+r*s) s q ≤ q^(r*s) *
      nativeComplexSlabRay l β F d s 0 := by
  have hgap := physTransferGap_zero l hβ
  have hZ := zero_lt_one.trans_le
    (one_le_normPartition l hβ F.rePart hl F.re_gaugeInvariant 0 le_rfl hgap)
  have component (G : BoundedSlabMark (NovSpatialTorus l) w)
      (hG : IsSlabGaugeInvariant (NovSpatialTorus l) G) :
      hardForwardDissip (unitCapSpecData l hβ G hG) (l.val-2*w) (d+r*s) s
          (normPartition l hβ l.val) q ≤ q^(r*s) * reflectedMoment l G β d := by
    rw [reflectedMoment_eq_ratio l hβ G hl hG 0 le_rfl hgap (by omega) (by omega)]
    simpa only [Nat.add_sub_cancel_left, unitCapSpecData] using
      hardForwardDissip_le_earlier (unitCapSpecData l hβ G hG)
        (L := l.val - 2*w) (a := d) (k := d+r*s) (s := s) hZ hq (by omega) (by omega)
  have hRe := component F.rePart F.re_gaugeInvariant
  have hIm := component F.imPart F.im_gaugeInvariant
  unfold complexHardForwardDissip
  simp only [nativeComplexSlabRay, zero_mul, add_zero, dif_pos (show w+d+w < l.val by omega),
    nativeReflectedComplexSlabPair_eq_add]
  rw [← reflectedMoment_eq_native l β F.rePart d (by omega),
    ← reflectedMoment_eq_native l β F.imPart d (by omega), mul_add]
  exact add_le_add hRe hIm


/-- The occupied forward band of the same complex Wilson slab persists
to any later lattice separation that fits on the same cylinder. -/
theorem nativeComplexSlab_forwardBand_ge_later
    (hl : 3 ≤ l.val) (F : ComplexSlabMark (NovSpatialTorus l) w) {a k s : ℕ}
    (ha : a ≤ k) (hL : 2*w+k+s+2 ≤ l.val) {qFar qNear : ℝ}
    (hFar : 0 ≤ qFar) (hBand : qFar ≤ qNear) :
    qFar ^ (k-a) * (complexHardForwardDissip l hβ F a s qNear -
      complexHardForwardDissip l hβ F a s qFar) ≤
      complexHardForwardDissip l hβ F k s qNear - complexHardForwardDissip l hβ F k s qFar := by
  have hZ := zero_lt_one.trans_le
    (one_le_normPartition l hβ F.rePart hl F.re_gaugeInvariant 0 le_rfl (physTransferGap_zero l hβ))
  have hRe := hardForwardDissip_band_ge_later (unitCapSpecData l hβ F.rePart F.re_gaugeInvariant)
    (L := l.val-2*w) (s := s) hZ hFar hBand ha (by omega)
  have hIm := hardForwardDissip_band_ge_later (unitCapSpecData l hβ F.imPart F.im_gaugeInvariant)
    (L := l.val-2*w) (s := s) hZ hFar hBand ha (by omega)
  unfold complexHardForwardDissip
  linarith only [hRe, hIm]

/-- A bounded physical band carries at least a quarter of the observed drop
floor. The earlier observation controls the upper tail even as the same
physical time interval spans more steps under mesh refinement. -/
theorem nativeComplexSlabRay_forwardBand_ge_quarter_of_observed_bounds
    (hl : 3 ≤ l.val) (F : ComplexSlabMark (NovSpatialTorus l) w) {d s r : ℕ}
    (hd : 0 < d) (hL : 2 * w + (d+r*s) + s + 2 ≤ l.val)
    {a τ lag B B₀ δ : ℝ} (ha : 0 < a) (hτ : 0 < τ) (hlag : 0 < lag)
    (hB : 0 < B) (hB₀ : 0 < B₀) (hδ : 0 < δ)
    (hstep : a*s ≤ τ) (hshift : lag ≤ a*(r*s : ℕ))
    (hfirst : nativeComplexSlabRay l β F d s 0 ≤ B₀)
    (hreturn : nativeComplexSlabRay l β F d s r ≤ B)
    (hdrop : δ ≤ nativeComplexSlabRay l β F d s r - nativeComplexSlabRay l β F d s (r+1)) :
    let M := δ / (2*τ*B)
    let U := max (M+1) (-Real.log (δ / (4*B₀)) / lag)
    0 < M ∧ M < U ∧ δ/4 ≤
      complexHardForwardDissip l hβ F (d+r*s) s (Real.exp (-(a*M))) -
        complexHardForwardDissip l hβ F (d+r*s) s (Real.exp (-(a*U))) := by
  intro M U
  have hM : 0 < M := div_pos hδ (by positivity)
  have hMU : M < U := (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_left _ _)
  have hU : 0 < U := hM.trans hMU
  have hlo := nativeComplexSlabRay_hardForward_ge_half_of_observed_bounds
    l hβ hl F hd hL ha hτ hB hδ hstep hreturn hdrop
  have htail := nativeComplexSlabRay_hardForward_le_earlier l hβ hl F hd hL
    (Real.exp_pos (-(a*U))).le
  have hlog : -U * lag ≤ Real.log (δ / (4*B₀)) := by
    have hh := (div_le_iff₀ hlag).mp
      (show -Real.log (δ / (4*B₀)) / lag ≤ U from le_max_right _ _)
    linarith only [hh]
  have hp : Real.exp (-(a*U)) ^ (r*s) ≤ δ / (4*B₀) := by
    rw [← Real.exp_nat_mul, ← Real.exp_log (div_pos hδ (by positivity) : 0 < δ / (4*B₀))]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right hshift hU.le
    calc
      _ = -(a * ((r*s : ℕ) : ℝ) * U) := by ring
      _ ≤ -U * lag := by linarith only [hh]
      _ ≤ _ := hlog
  have hhigh : complexHardForwardDissip l hβ F (d+r*s) s (Real.exp (-(a*U))) ≤ δ/4 := by
    refine htail.trans ((mul_le_mul_of_nonneg_left hfirst (pow_nonneg (Real.exp_pos _).le _)).trans ?_)
    exact (mul_le_mul_of_nonneg_right hp hB₀.le).trans_eq (by field_simp)
  exact ⟨hM, hMU, by linarith only [hlo, hhigh]⟩

end Wilson

/-- Gap-free comparison for the literal reflected Wilson word on one periodic
torus. The base mark lies in `[a,a+w]`, and the right word is translated by
`j*s` native time steps. A single mark gives all returns through `r+1`. -/
theorem wilsonFamily_reflectedWord_firstDiff_le_vac_add_reference
    {g : YangMills.GaugeGroup} (hg : g.core = NovSUtwo)
    (D : YM.Family g.core) (hD : D.Makes) (N p : ℕ) (hβ : 0 ≤ D.beta N p)
    {a w n : ℕ} (v : Fin n → D.book.Token)
    (x : Fin n → YM.Lattice.Site (D.side N p))
    (hfit : ∀ i, D.ref (v i).1 ≤ N)
    (hx : SeamDisjointWindow (D.side N p) a w)
    (hex : ∀ i, WindowEnclosesSlab (D.side N p) a w (x i)
      (stencilRadius (D.localSection (v i).1).stencil))
    {s r : ℕ} (hr : 0 < r)
    (hL : 2 * w + (2 * a + r * s) + s + 2 ≤ (D.side N p).val) :
    let L := D.side N p
    let k (j : ℕ) : Fin L.val := ⟨j * s % L.val, Nat.mod_lt _ L.pos⟩
    let R (j : ℕ) :=
      ((YangMills.wilsonFamily D).finiteMoment N p
        (Fin.addCases (motive := fun _ => D.book.Token)
          (fun i => D.book.reflectedToken YM.timeAxis (v i.rev)) v)
        (Fin.addCases (motive := fun _ => YM.Lattice.Site L)
          (fun i => YangMills.Wilson.timeMirror (x i.rev))
          (fun i => x i + nativeTimeShift L (k j)))).re
    ∃ M : ComplexSlabMark (NovSpatialTorus L) w,
      (∀ j ≤ r + 1, R j = nativeComplexSlabRay L (D.beta N p) M (2 * a) s j) ∧
      R r - R (r + 1) ≤
        complexVacuumLaunch L hβ M (2 * a + r * s) -
          complexVacuumLaunch L hβ M (2 * a + (r + 1) * s) + R 0 / (r : ℝ) := by
  dsimp only
  let L := D.side N p
  let k (j : ℕ) : Fin L.val := ⟨j * s % L.val, Nat.mod_lt _ L.pos⟩
  have ha := hx.a_pos
  have hhi := hx.hi_lt
  have hmax : (r + 1) * s = r * s + s := by rw [Nat.add_mul, one_mul]
  have hstays (j : ℕ) (hj : j ≤ r + 1) : a + j * s + w < L.val := by
    have hj' := Nat.mul_le_mul_right s hj
    rw [hmax] at hj'
    change _ < (D.side N p).val
    omega
  have hwin (j : ℕ) (hj : j ≤ r + 1) : (a + (k j).val) % L.val + w < L.val := by
    have hstay := hstays j hj
    change (a + j * s % L.val) % L.val + w < L.val
    rw [Nat.mod_eq_of_lt (show j * s < L.val by omega),
      Nat.mod_eq_of_lt (show a + j * s < L.val by omega)]
    exact hstay
  have hpos (j : ℕ) (hj : j ≤ r + 1) :
      (w + (2 * a + j * s) + (L.val - (a + w))) % L.val = (a + (k j).val) % L.val := by
    have hstay := hstays j hj
    have hshift : w + (2 * a + j * s) + (L.val - (a + w)) = L.val + (a + j * s) := by
      omega
    change _ = (a + j * s % L.val) % L.val
    rw [hshift, Nat.add_mod_left, Nat.mod_eq_of_lt (show j * s < L.val by omega)]
  obtain ⟨M, hM⟩ := wilsonFamily_reflected_translates_eq_nativeComplexSlabRay
    hg D hD N p v x hfit hx hex (2 * a) s (r + 1) k (by omega) hwin hpos
  refine ⟨M, hM, ?_⟩
  rw [hM r (by omega), hM (r + 1) le_rfl, hM 0 (by omega)]
  have hside : 3 ≤ L.val := by change 3 ≤ (D.side N p).val; omega
  exact nativeComplexSlabRay_firstDiff_le_vac_add_reference L hβ hside M (by omega) hr hL

/-- The measured decrease of one literal November reflected word detects
hard forward transition weight in the same native slab, in the original
reflection order and at arbitrary slab width. -/
theorem wilsonFamily_reflectedWord_firstDiff_le_soft_add_hard
    {g : YangMills.GaugeGroup} (hg : g.core = NovSUtwo)
    (D : YM.Family g.core) (hD : D.Makes) (N p : ℕ) (hβ : 0 ≤ D.beta N p)
    {a w n : ℕ} (v : Fin n → D.book.Token)
    (x : Fin n → YM.Lattice.Site (D.side N p))
    (hfit : ∀ i, D.ref (v i).1 ≤ N)
    (hx : SeamDisjointWindow (D.side N p) a w)
    (hex : ∀ i, WindowEnclosesSlab (D.side N p) a w (x i)
      (stencilRadius (D.localSection (v i).1).stencil))
    {s r : ℕ} (hr : 0 < r)
    (hL : 2 * w + (2 * a + r * s) + s + 2 ≤ (D.side N p).val)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    let L := D.side N p
    let k (j : ℕ) : Fin L.val := ⟨j * s % L.val, Nat.mod_lt _ L.pos⟩
    let R (j : ℕ) :=
      ((YangMills.wilsonFamily D).finiteMoment N p
        (Fin.addCases (motive := fun _ => D.book.Token)
          (fun i => D.book.reflectedToken YM.timeAxis (v i.rev)) v)
        (Fin.addCases (motive := fun _ => YM.Lattice.Site L)
          (fun i => YangMills.Wilson.timeMirror (x i.rev))
          (fun i => x i + nativeTimeShift L (k j)))).re
    ∃ M : ComplexSlabMark (NovSpatialTorus L) w,
      (∀ j ≤ r + 1, R j = nativeComplexSlabRay L (D.beta N p) M (2 * a) s j) ∧
      R r - R (r + 1) ≤ (1 - q ^ s) * R r +
        complexHardForwardDissip L hβ M (2 * a + r * s) s q := by
  dsimp only
  obtain ⟨M, hM, _⟩ := wilsonFamily_reflectedWord_firstDiff_le_vac_add_reference
    hg D hD N p hβ v x hfit hx hex hr hL
  dsimp only at hM
  refine ⟨M, hM, ?_⟩
  rw [hM r (by omega), hM (r+1) le_rfl]
  have hside : 3 ≤ (D.side N p).val := by
    have := hx.a_pos
    omega
  exact nativeComplexSlabRay_firstDiff_le_soft_add_hard (D.side N p) hβ hside M
    (by have := hx.a_pos; omega) hL hq0 hq1

/-- The same three literal word returns bound the forward dissipation in a
finite physical energy interval, with endpoints fixed by the observed bounds. -/
theorem wilsonFamily_reflectedWord_occupied_physical_band
    {g : YangMills.GaugeGroup} (hg : g.core = NovSUtwo)
    (D : YM.Family g.core) (hD : D.Makes) (N p : ℕ) (hβ : 0 ≤ D.beta N p)
    {a w n : ℕ} (v : Fin n → D.book.Token)
    (x : Fin n → YM.Lattice.Site (D.side N p))
    (hfit : ∀ i, D.ref (v i).1 ≤ N)
    (hx : SeamDisjointWindow (D.side N p) a w)
    (hex : ∀ i, WindowEnclosesSlab (D.side N p) a w (x i)
      (stencilRadius (D.localSection (v i).1).stencil))
    {s r : ℕ} (hr : 0 < r)
    (hL : 2 * w + (2 * a + r * s) + s + 2 ≤ (D.side N p).val)
    {mesh τ lag B B₀ δ : ℝ} (hmesh : 0 < mesh) (hτ : 0 < τ) (hlag : 0 < lag)
    (hB : 0 < B) (hB₀ : 0 < B₀) (hδ : 0 < δ)
    (hstep : mesh*s ≤ τ) (hshift : lag ≤ mesh*(r*s : ℕ)) :
    let L := D.side N p
    let k (j : ℕ) : Fin L.val := ⟨j * s % L.val, Nat.mod_lt _ L.pos⟩
    let R (j : ℕ) :=
      ((YangMills.wilsonFamily D).finiteMoment N p
        (Fin.addCases (motive := fun _ => D.book.Token)
          (fun i => D.book.reflectedToken YM.timeAxis (v i.rev)) v)
        (Fin.addCases (motive := fun _ => YM.Lattice.Site L)
          (fun i => YangMills.Wilson.timeMirror (x i.rev))
          (fun i => x i + nativeTimeShift L (k j)))).re
    R 0 ≤ B₀ → R r ≤ B → δ ≤ R r - R (r+1) →
    ∃ F : ComplexSlabMark (NovSpatialTorus L) w,
      (∀ j ≤ r + 1, R j = nativeComplexSlabRay L (D.beta N p) F (2 * a) s j) ∧
      let M := δ / (2*τ*B)
      let U := max (M+1) (-Real.log (δ / (4*B₀)) / lag)
      0 < M ∧ M < U ∧ δ/4 ≤
        complexHardForwardDissip L hβ F (2*a+r*s) s (Real.exp (-(mesh*M))) -
          complexHardForwardDissip L hβ F (2*a+r*s) s (Real.exp (-(mesh*U))) := by
  dsimp only
  intro hfirst hreturn hdrop
  obtain ⟨F, hF, _⟩ := wilsonFamily_reflectedWord_firstDiff_le_vac_add_reference
    hg D hD N p hβ v x hfit hx hex hr hL
  dsimp only at hF
  refine ⟨F, hF, ?_⟩
  rw [hF 0 (by omega)] at hfirst
  rw [hF r (by omega)] at hreturn
  rw [hF r (by omega), hF (r+1) le_rfl] at hdrop
  have hside : 3 ≤ (D.side N p).val := by
    have := hx.a_pos
    omega
  exact nativeComplexSlabRay_forwardBand_ge_quarter_of_observed_bounds
    (D.side N p) hβ hside F (by have := hx.a_pos; omega) hL
    hmesh hτ hlag hB hB₀ hδ hstep hshift hfirst hreturn hdrop

end NovemberBridge.WilsonThermalTransitionWindow

#print axioms NovemberBridge.WilsonThermalTransitionWindow.transitionWindow_excited
#print axioms NovemberBridge.WilsonThermalTransitionWindow.reflectedMoment_firstDiff_le_window

#print axioms NovemberBridge.WilsonThermalTransitionWindow.transitionWindow_le_excitedBlock
#print axioms NovemberBridge.WilsonThermalTransitionWindow.nativeReflectedComplexSlabPair_firstDiff_le_window

#print axioms NovemberBridge.WilsonThermalTransitionWindow.nativeComplexSlabRay_firstDiff_le_vac_add_thermal

#print axioms NovemberBridge.WilsonThermalTransitionWindow.nativeComplexSlabRay_firstDiff_le_vac_add_reference

#print axioms NovemberBridge.WilsonThermalTransitionWindow.wilsonFamily_reflectedWord_firstDiff_le_vac_add_reference

#print axioms NovemberBridge.WilsonThermalTransitionWindow.ratio_firstDiff_le_soft_add_hard
#print axioms NovemberBridge.WilsonThermalTransitionWindow.nativeComplexSlabRay_firstDiff_le_soft_add_hard
#print axioms NovemberBridge.WilsonThermalTransitionWindow.wilsonFamily_reflectedWord_firstDiff_le_soft_add_hard
#print axioms NovemberBridge.WilsonThermalTransitionWindow.nativeComplexSlabRay_hardForward_ge_half_of_observed_bounds

#print axioms NovemberBridge.WilsonThermalTransitionWindow.hardForwardDissip_le_earlier
#print axioms NovemberBridge.WilsonThermalTransitionWindow.hardForwardDissip_sub_eq_band

#print axioms NovemberBridge.WilsonThermalTransitionWindow.nativeComplexSlabRay_hardForward_le_earlier
#print axioms NovemberBridge.WilsonThermalTransitionWindow.nativeComplexSlabRay_forwardBand_ge_quarter_of_observed_bounds
#print axioms NovemberBridge.WilsonThermalTransitionWindow.wilsonFamily_reflectedWord_occupied_physical_band

#print axioms NovemberBridge.WilsonThermalTransitionWindow.hardForwardDissip_band_ge_later
#print axioms NovemberBridge.WilsonThermalTransitionWindow.nativeComplexSlab_forwardBand_ge_later
