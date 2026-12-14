import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Doubling defects: bulk cancellation, spectral stability, telescoping

Elementary facts behind a cutoff-uniform comparison of a doubling defect
`k · log Z(box) − log Z(doubled box)` (`k = 2^d`; `k = 16` for the 4D cube deficit).

* `doublingDefect_shift`: a common additive shift of every exponent (a bulk vacuum term
  proportional to the volume) cancels exactly in the doubling combination.
* `crossDefect_eq`: if the two boxes carry *different* shifts `c` and `c'`, the combination is
  the defect plus `k · (c' − c)`. This is the toy form of the level-zero `contrast_split`.
* `abs_log_tsum_exp_sub_le`, `abs_doublingDefect_sub_le`: `log ∑ exp (−t)` is `1`-Lipschitz for
  the sup distance of the exponents, so the defect is `2k`-Lipschitz.
* `abs_doublingDefect_sub_le_of_stripped`: a comparison between two cutoffs holds as soon as the
  bulk-stripped exponents are uniformly close. The bulk shifts themselves may diverge.
* `abs_sub_le_sum_Ico`, `abs_sub_le_geometric`: telescoping a per-step comparison into a
  cutoff-uniform one.

The model behind the spectral statements: partition functions of the form
`Z(box) = ∑ᵢ exp(−tᵢ)` and `Z(doubled box) = ∑ᵢ exp(−k tᵢ)` with the same index set. This is
exact for 2D lattice gauge theory on tori (character expansion, `tᵢ = −L² log cᵢ(β)`). It is
not a statement about 4D Yang–Mills.

scope: "exploratory_research". verification_level: 2 (audited: false).
-/

set_option autoImplicit false

noncomputable section

namespace MathIR.YM.DoublingDefectComparison

open scoped BigOperators

variable {ι : Type*}

/-- `k · log ∑ exp(−t) − log ∑ exp(−k t)`: the doubling defect of the spectral data `t`. -/
def doublingDefect (k : ℝ) (t : ι → ℝ) : ℝ :=
  k * Real.log (∑' i, Real.exp (-t i)) - Real.log (∑' i, Real.exp (-(k * t i)))

/-- Same with different spectral data on the two boxes. -/
def crossDefect (k : ℝ) (t t' : ι → ℝ) : ℝ :=
  k * Real.log (∑' i, Real.exp (-t i)) - Real.log (∑' i, Real.exp (-(k * t' i)))

theorem tsum_exp_neg_add (t : ι → ℝ) (c : ℝ) :
    ∑' i, Real.exp (-(t i + c)) = Real.exp (-c) * ∑' i, Real.exp (-t i) := by
  rw [← tsum_mul_left]
  congr 1
  funext i
  rw [← Real.exp_add]
  congr 1
  ring

theorem log_tsum_exp_neg_add (t : ι → ℝ) (c : ℝ) (hpos : 0 < ∑' i, Real.exp (-t i)) :
    Real.log (∑' i, Real.exp (-(t i + c))) = -c + Real.log (∑' i, Real.exp (-t i)) := by
  rw [tsum_exp_neg_add, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]

/-- The two boxes carry shifts `c` and `c'`: the combination is the defect plus `k (c' − c)`.
With `c = c'` (a common bulk term per unit volume) the shift cancels exactly. -/
theorem crossDefect_eq (k : ℝ) (t : ι → ℝ) (c c' : ℝ)
    (h1 : 0 < ∑' i, Real.exp (-t i)) (hk : 0 < ∑' i, Real.exp (-(k * t i))) :
    crossDefect k (fun i => t i + c) (fun i => t i + c') =
      doublingDefect k t + k * (c' - c) := by
  unfold crossDefect doublingDefect
  have e : (fun i => -(k * (t i + c'))) = fun i => -((k * t i) + k * c') := by
    funext i; ring
  have h2 : ∑' i, Real.exp (-(k * (t i + c'))) =
      ∑' i, Real.exp (-((k * t i) + k * c')) := by
    congr 1
    funext i
    congr 1
    ring
  rw [log_tsum_exp_neg_add t c h1, h2, log_tsum_exp_neg_add (fun i => k * t i) (k * c') hk]
  ring

/-- Bulk cancellation: a common additive shift of every exponent leaves the defect unchanged. -/
theorem doublingDefect_shift (k : ℝ) (t : ι → ℝ) (c : ℝ)
    (h1 : 0 < ∑' i, Real.exp (-t i)) (hk : 0 < ∑' i, Real.exp (-(k * t i))) :
    doublingDefect k (fun i => t i + c) = doublingDefect k t := by
  have h := crossDefect_eq k t c c h1 hk
  unfold crossDefect at h
  rw [sub_self, mul_zero, add_zero] at h
  exact h

/-- Positivity of a summable exponential sum on a nonempty index type. -/
theorem tsum_exp_neg_pos [Nonempty ι] (t : ι → ℝ) (hs : Summable fun i => Real.exp (-t i)) :
    0 < ∑' i, Real.exp (-t i) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact hs.tsum_pos (fun i => (Real.exp_pos _).le) i₀ (Real.exp_pos _)

/-- One-sided stability of `log ∑ exp(−t)`. -/
theorem log_tsum_exp_le_add [Nonempty ι] {t t' : ι → ℝ} {ε : ℝ}
    (hs : Summable fun i => Real.exp (-t i)) (hs' : Summable fun i => Real.exp (-t' i))
    (h : ∀ i, t i - ε ≤ t' i) :
    Real.log (∑' i, Real.exp (-t' i)) ≤ ε + Real.log (∑' i, Real.exp (-t i)) := by
  have hpos := tsum_exp_neg_pos t hs
  have hpos' := tsum_exp_neg_pos t' hs'
  have hle : ∑' i, Real.exp (-t' i) ≤ Real.exp ε * ∑' i, Real.exp (-t i) := by
    rw [← tsum_mul_left]
    refine hs'.tsum_le_tsum (fun i => ?_) (hs.mul_left _)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [h i])
  have := Real.log_le_log hpos' hle
  rwa [Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp] at this

/-- `log ∑ exp(−t)` is `1`-Lipschitz for the sup distance of the exponents. -/
theorem abs_log_tsum_exp_sub_le [Nonempty ι] {t t' : ι → ℝ} {ε : ℝ}
    (hs : Summable fun i => Real.exp (-t i)) (hs' : Summable fun i => Real.exp (-t' i))
    (h : ∀ i, |t i - t' i| ≤ ε) :
    |Real.log (∑' i, Real.exp (-t i)) - Real.log (∑' i, Real.exp (-t' i))| ≤ ε := by
  have h1 := log_tsum_exp_le_add hs hs' (ε := ε) (fun i => by
    have := (abs_le.mp (h i)).2; linarith)
  have h2 := log_tsum_exp_le_add hs' hs (ε := ε) (fun i => by
    have := (abs_le.mp (h i)).1; linarith)
  rw [abs_le]
  constructor <;> linarith

/-- The doubling defect is `2k`-Lipschitz in the sup distance of the spectral data. -/
theorem abs_doublingDefect_sub_le [Nonempty ι] {k : ℝ} (hk : 0 ≤ k) {t t' : ι → ℝ} {ε : ℝ}
    (hs : Summable fun i => Real.exp (-t i)) (hs' : Summable fun i => Real.exp (-t' i))
    (hks : Summable fun i => Real.exp (-(k * t i)))
    (hks' : Summable fun i => Real.exp (-(k * t' i)))
    (h : ∀ i, |t i - t' i| ≤ ε) :
    |doublingDefect k t - doublingDefect k t'| ≤ 2 * k * ε := by
  have a := abs_log_tsum_exp_sub_le hs hs' h
  have b := abs_log_tsum_exp_sub_le hks hks' (ε := k * ε) (fun i => by
    rw [← mul_sub, abs_mul, abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left (h i) hk)
  unfold doublingDefect
  have e : k * Real.log (∑' i, Real.exp (-t i)) - Real.log (∑' i, Real.exp (-(k * t i))) -
      (k * Real.log (∑' i, Real.exp (-t' i)) - Real.log (∑' i, Real.exp (-(k * t' i)))) =
      k * (Real.log (∑' i, Real.exp (-t i)) - Real.log (∑' i, Real.exp (-t' i))) -
      (Real.log (∑' i, Real.exp (-(k * t i))) - Real.log (∑' i, Real.exp (-(k * t' i)))) := by
    ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hk]
  nlinarith [mul_le_mul_of_nonneg_left a hk]

/-- Cutoff comparison from bulk-stripped spectral data. The data at two cutoffs are written
`t = s + c` and `t' = s' + c'` with arbitrary bulk shifts `c`, `c'`. If the stripped data `s`,
`s'` are uniformly `ε`-close, the defects are `2kε`-close, however far apart `c` and `c'` are. -/
theorem abs_doublingDefect_sub_le_of_stripped [Nonempty ι] {k : ℝ} (hk : 0 ≤ k)
    {s s' : ι → ℝ} {c c' ε : ℝ}
    (hs : Summable fun i => Real.exp (-s i)) (hs' : Summable fun i => Real.exp (-s' i))
    (hks : Summable fun i => Real.exp (-(k * s i)))
    (hks' : Summable fun i => Real.exp (-(k * s' i)))
    (h : ∀ i, |s i - s' i| ≤ ε) :
    |doublingDefect k (fun i => s i + c) - doublingDefect k (fun i => s' i + c')| ≤
      2 * k * ε := by
  rw [doublingDefect_shift k s c (tsum_exp_neg_pos s hs) (tsum_exp_neg_pos _ hks),
    doublingDefect_shift k s' c' (tsum_exp_neg_pos s' hs') (tsum_exp_neg_pos _ hks')]
  exact abs_doublingDefect_sub_le hk hs hs' hks hks' h

/-! ### Telescoping a per-step comparison -/

/-- A per-step bound telescopes. -/
theorem abs_sub_le_sum_Ico (x e : ℕ → ℝ) (hstep : ∀ n, |x (n+1) - x n| ≤ e n)
    {K N : ℕ} (hKN : K ≤ N) :
    |x N - x K| ≤ ∑ n ∈ Finset.Ico K N, e n := by
  induction N, hKN using Nat.le_induction with
  | base => simp
  | succ N hKN ih =>
    rw [Finset.sum_Ico_succ_top hKN]
    calc |x (N+1) - x K| = |(x (N+1) - x N) + (x N - x K)| := by ring_nf
      _ ≤ |x (N+1) - x N| + |x N - x K| := abs_add_le _ _
      _ ≤ _ := by linarith [hstep N]

/-- A geometric per-step bound `C ρⁿ` gives the cutoff-uniform bound `C ρᴷ / (1 − ρ)`. -/
theorem abs_sub_le_geometric (x : ℕ → ℝ) {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hstep : ∀ n, |x (n+1) - x n| ≤ C * ρ^n) {K N : ℕ} (hKN : K ≤ N) :
    |x N - x K| ≤ C * ρ^K / (1 - ρ) := by
  refine (abs_sub_le_sum_Ico x _ hstep hKN).trans ?_
  have h1ρ : 0 < 1 - ρ := by linarith
  rw [le_div_iff₀ h1ρ]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hKN
  have hsum : ∑ n ∈ Finset.Ico K (K + j), C * ρ^n = C * ρ^K * ∑ i ∈ Finset.range j, ρ^i := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [pow_add]
    ring
  rw [hsum]
  have hgeom : (∑ i ∈ Finset.range j, ρ^i) * (1 - ρ) = 1 - ρ^j := by
    rw [← neg_sub, mul_neg, geom_sum_mul]
    ring
  have hρj : 0 ≤ ρ^j := pow_nonneg hρ j
  have hCK : 0 ≤ C * ρ^K := mul_nonneg hC (pow_nonneg hρ K)
  calc C * ρ^K * (∑ i ∈ Finset.range j, ρ^i) * (1 - ρ)
      = C * ρ^K * (1 - ρ^j) := by rw [mul_assoc, hgeom]
    _ ≤ C * ρ^K := by nlinarith

end MathIR.YM.DoublingDefectComparison

end

#print axioms MathIR.YM.DoublingDefectComparison.crossDefect_eq
#print axioms MathIR.YM.DoublingDefectComparison.doublingDefect_shift
#print axioms MathIR.YM.DoublingDefectComparison.abs_log_tsum_exp_sub_le
#print axioms MathIR.YM.DoublingDefectComparison.abs_doublingDefect_sub_le
#print axioms MathIR.YM.DoublingDefectComparison.abs_doublingDefect_sub_le_of_stripped
#print axioms MathIR.YM.DoublingDefectComparison.abs_sub_le_sum_Ico
#print axioms MathIR.YM.DoublingDefectComparison.abs_sub_le_geometric
