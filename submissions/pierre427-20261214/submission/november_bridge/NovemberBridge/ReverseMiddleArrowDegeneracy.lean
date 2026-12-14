import NovemberBridge.ReverseMiddleArrow
import NovemberBridge.BidirectionalLoop
import NovemberBridge.ReverseMiddleArrowStrongTarget

/-! # The reverse middle arrow is a deficit statement (degeneracy of node A)

`TwoChainEndpoint.Represents L β h n c ε` compares only `log Z`: the bare cube partition function
at side `L` with `exp(c n⁴) Z_h(n)`, with a **free** vacuum density `c`. Node A
(`ReverseMiddle.GoodASharp`) asks for this at the two sides `M n` and `M (2n)` with one `c`.
A constant density has `influenceNorm = 0` and fits the first side exactly through `c`; the second
side then fits within `ε` iff the bare cube deficit at side `M n` is within `ε` of `0`. So:

* `influenceNorm_const`: `influenceNorm (constObs κ) = 0`.
* `goodASharp_of_deficit`: `cubeDeficit (M n) β ≤ ε` at an admissible side `M n` (`M ≥ 1`,
  `n ≥ 2`, `β ≥ 0`) gives `GoodASharp Adm r ρ ε n β` for every `r` and every `ρ ≥ 0`
  (constant density).
* `reverseMiddleArrow_of_deficitImprovement`: the pure finite-size statement
  "`GoodB κw β` ⇒ some admissible `M n` has `cubeDeficit (M n) β ≤ ε`" implies the arrow.
* `deficitImprovement_of_reverseMiddleArrow`: conversely, with the proved sharp IR claim the
  arrow gives "`GoodB κw β` ⇒ some admissible `M n` has `cubeDeficit (M n) β ≤ 1/200 - δ + 17 ε`".

So, up to the constants `ε` versus `1/200 - δ + 17 ε`, **the arrow is deficit improvement within
the admissible window; node A carries no locality content.** The local effective density of
node A is never needed to make the arrow true.

* `reverseMiddleArrow_noBudget_dyadic`: with `noBudget`, `κw ≤ 1/200`, `ε > 0`, `ρ ≥ 0` and dyadic
  coarse side `n = 2^j` (`j ≥ 1`), the arrow is a **theorem** (cube doubling,
  `cubeDeficit_dyadic_sharp`). Without a budget the arrow has content only for `κw > 1/200`.
* `not_reverseMiddleArrow_constBudget`: for a constant budget `Λ ≡ Λ₀` the arrow is **false** at
  every parameter choice with the margin, for `n ≥ n₀(r, ρ, δ)` (it would give a weak-coupling base
  case at bounded side, refuted by `Bidirectional.no_weakCoupling_base_constBudget`).

* `goodASharp_of_goodAStrong`, `reverseMiddleArrow_of_strong`: the measure-level node A
  (`ReverseMiddleArrowStrongTarget`) implies node A, and the strong arrow implies the arrow.

The substantive form of the open leg is therefore the budgeted one: deficit improvement inside a
growing physical window, i.e. the crossover.

scope: "exploratory_research". classification: proved characterization of the open arrow.
what_it_does_not_establish:
- Does NOT prove the arrow for any budget that grows with `β` (the physical case).
- Does NOT prove the locality-carrying version `ReverseMiddleArrowStrong`
  (`ReverseMiddleArrowStrongTarget`); `reverseMiddleArrow_of_strong` only shows it is stronger.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.ReverseMiddle.Degeneracy

open MathIR.YM.SU2WilsonBoxPurity MathIR.YM.CanonicalStrongCouplingMixing
open NovemberBridge.TwoChainEndpoint NovemberBridge.ThreeRegionLoop NovemberBridge.IRSharp
open NovemberBridge.ReverseMiddle NovemberBridge.Bidirectional

/-- Constant densities have zero sharp influence norm. -/
theorem influenceNorm_const (κ : ℝ) : influenceNorm (constObs κ) = 0 := by
  simp [influenceNorm, influenceRow, pairsDir, constObs]

/-- P1a (sufficiency of a pure deficit statement). A small bare deficit at an admissible
side `M n` is already a `GoodASharp` witness (constant density, ρ = 0). -/
theorem goodASharp_of_deficit {Adm : Admissible} {r : ℕ} {ρ ε : ℝ} {n : ℕ} [NeZero n]
    [NeZero (2 * n)] {β : ℝ} (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) {M : ℕ} (hM : 1 ≤ M)
    (hn : 2 ≤ n) (hAdm : Adm β (M * n)) (hD : cubeDeficit (M * n) β ≤ ε) :
    GoodASharp Adm r ρ ε n β := by
  set c := Real.log (partition (cube (M * n)) β) / (n : ℝ) ^ 4 with hc
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz (m : ℕ) [NeZero m] : Real.log (effZ (constObs 0) m) = 0 := by
    rw [effZ_const, mul_zero, Real.exp_zero, Real.log_one]
  refine ⟨M, constObs 0, c, hM, hAdm, suppInBox_const 0 r, by rw [influenceNorm_const]; exact hρ,
    ?_, ?_⟩
  · unfold Represents
    rw [hz]
    have : c * (n : ℝ) ^ 4 = Real.log (partition (cube (M * n)) β) := by
      rw [hc]; field_simp
    rw [this]; simp; linarith [cubeDeficit_nonneg (show 2 ≤ M * n by nlinarith) hβ]
  · unfold Represents
    rw [hz]
    have hdef : cubeDeficit (M * n) β =
        16 * Real.log (partition (cube (M * n)) β) -
          Real.log (partition (cube (M * (2 * n))) β) := by
      change 16 * Real.log (partition (cube (M * n)) β) -
        Real.log (partition (cube (2 * (M * n))) β) = _
      rw [show 2 * (M * n) = M * (2 * n) by ring]
    have hnn := cubeDeficit_nonneg (show 2 ≤ M * n by nlinarith) hβ
    have : c * (((2 * n : ℕ)) : ℝ) ^ 4 = 16 * Real.log (partition (cube (M * n)) β) := by
      rw [hc]; push_cast; field_simp; ring
    rw [this, abs_le]
    constructor <;> linarith

/-- P1 (deficit sandwich). The reverse arrow is implied by a pure finite-size statement on
bare cube deficits at sides `M n`; conversely (proved arrow `A → B`) it implies one with the
constant `1/200 - δ + 17 ε`. No locality is used on either side. -/
theorem reverseMiddleArrow_of_deficitImprovement {Adm : Admissible} {κw : ℝ} {r : ℕ}
    {ρ ε : ℝ} {n : ℕ} [NeZero n] [NeZero (2 * n)] (hρ : 0 ≤ ρ) (hn : 2 ≤ n)
    (h : ∀ β, 0 ≤ β → GoodB Adm κw β →
      ∃ M : ℕ, 1 ≤ M ∧ Adm β (M * n) ∧ cubeDeficit (M * n) β ≤ ε) :
    ReverseMiddleArrow Adm κw r ρ ε n := by
  intro β hβ hB
  obtain ⟨M, hM, hAdm, hD⟩ := h β hβ hB
  exact goodASharp_of_deficit hρ hβ hM hn hAdm hD

theorem deficitImprovement_of_reverseMiddleArrow {Adm : Admissible} {κw : ℝ} {r : ℕ}
    {ρ ε δ : ℝ} {n : ℕ} [NeZero n] [NeZero (2 * n)] (_hn : 2 ≤ n)
    (hIR : IRClaimSharpNoBudget r ρ δ n) (hRMA : ReverseMiddleArrow Adm κw r ρ ε n) :
    ∀ β, 0 ≤ β → GoodB Adm κw β →
      ∃ M : ℕ, 1 ≤ M ∧ Adm β (M * n) ∧ cubeDeficit (M * n) β ≤ 1/200 - δ + 17 * ε := by
  intro β hβ hB
  obtain ⟨M, h, c, hM, hAdm, hr, hρ, h1, h2⟩ := hRMA β hβ hB
  exact ⟨M, hM, hAdm, (cubeDeficit_le_effDeficit h1 h2).trans (by linarith [hIR h hr hρ])⟩

/-- P2 (the unbudgeted arrow is a theorem below 1/200 for dyadic coarse sides). -/
theorem reverseMiddleArrow_noBudget_dyadic {κw ε ρ : ℝ} (hκw : κw ≤ 1/200) (hε : 0 < ε)
    (hρ : 0 ≤ ρ) (r j : ℕ) (hj : 1 ≤ j) [NeZero (2 ^ j)] [NeZero (2 * 2 ^ j)] :
    ReverseMiddleArrow noBudget κw r ρ ε (2 ^ j) := by
  apply reverseMiddleArrow_of_deficitImprovement hρ
    (by calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj)
  intro β hβ hB
  obtain ⟨L, hL, -, hD⟩ := hB
  -- choose k ≥ j with (1/2)^(2^k) ≤ 100 ε
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (1/2 : ℝ) ^ (2 ^ (k + j)) ≤ 100 * ε := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 100 * ε by positivity)
      (show (1/2 : ℝ) < 1 by norm_num)
    refine ⟨k, (pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_).trans hk.le⟩
    calc k ≤ 2 ^ k := Nat.lt_two_pow_self.le
      _ ≤ 2 ^ (k + j) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hd := (cubeDeficit_dyadic_sharp hL hβ (hD.trans hκw) (k + j)).2
  refine ⟨2 ^ k * L, Nat.one_le_iff_ne_zero.mpr (by positivity), trivial, ?_⟩
  have he : 2 ^ k * L * 2 ^ j = 2 ^ (k + j) * L := by rw [pow_add]; ring
  rw [he]
  linarith

/-- P3 (bounded windows refute the arrow). For a constant budget the reverse arrow fails at
every admissible parameter choice (n large enough for the proved sharp IR claim). -/
theorem not_reverseMiddleArrow_constBudget (r : ℕ) {ρ δ : ℝ} (hρ : ρ < 1) (hδ : δ < 1 / 200) :
    ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n] [NeZero (2 * n)], n₀ ≤ n →
      ∀ {Λ₀ : ℝ}, 4 ≤ Λ₀ → ∀ {κs κw ε : ℝ}, 0 ≤ κs → κs ≤ 1/200 → κs < κw →
        1/200 - δ + 17 * ε ≤ κs →
          ¬ ReverseMiddleArrow (budget fun _ => Λ₀) κw r ρ ε n := by
  obtain ⟨n₀, hn₀⟩ := bootstrap_budget_of_reverseMiddleArrow_eventually r hρ hδ
  refine ⟨n₀, fun n _ _ hn Λ₀ hΛ₀ κs κw ε hκs0 hκs hκ hm hRMA => ?_⟩
  have hall := hn₀ n hn (Λ := fun _ => Λ₀) (fun _ _ _ => le_rfl) hΛ₀ hκs0 hκ hm hRMA
  obtain ⟨β₀, hβ₀⟩ := no_weakCoupling_base_constBudget Λ₀
  exact hβ₀ (max β₀ 0) (le_max_left _ _) κs hκs (hall _ (le_max_right _ _))

/-- The measure-level node A implies node A (forget the measure clause). -/
theorem goodASharp_of_goodAStrong {Adm : Admissible} {r : ℕ} {ρ ε : ℝ} {n : ℕ} [NeZero n]
    [NeZero (2 * n)] {β : ℝ} (h : GoodAStrong Adm r ρ ε n β) : GoodASharp Adm r ρ ε n β := by
  obtain ⟨M, _, f, c, hM, hAdm, hr, hρ, h1, h2, -⟩ := h
  exact ⟨M, f, c, hM, hAdm, hr, hρ, h1, h2⟩

/-- The strong arrow implies the arrow. -/
theorem reverseMiddleArrow_of_strong {Adm : Admissible} {κw : ℝ} {r : ℕ} {ρ ε : ℝ} {n : ℕ}
    [NeZero n] [NeZero (2 * n)] (h : ReverseMiddleArrowStrong Adm κw r ρ ε n) :
    ReverseMiddleArrow Adm κw r ρ ε n :=
  fun β hβ hB => goodASharp_of_goodAStrong (h β hβ hB)

end NovemberBridge.ReverseMiddle.Degeneracy

end

#print axioms NovemberBridge.ReverseMiddle.Degeneracy.influenceNorm_const
#print axioms NovemberBridge.ReverseMiddle.Degeneracy.goodASharp_of_deficit
#print axioms NovemberBridge.ReverseMiddle.Degeneracy.reverseMiddleArrow_of_deficitImprovement
#print axioms NovemberBridge.ReverseMiddle.Degeneracy.deficitImprovement_of_reverseMiddleArrow
#print axioms NovemberBridge.ReverseMiddle.Degeneracy.reverseMiddleArrow_noBudget_dyadic
#print axioms NovemberBridge.ReverseMiddle.Degeneracy.not_reverseMiddleArrow_constBudget
#print axioms NovemberBridge.ReverseMiddle.Degeneracy.goodASharp_of_goodAStrong
#print axioms NovemberBridge.ReverseMiddle.Degeneracy.reverseMiddleArrow_of_strong
