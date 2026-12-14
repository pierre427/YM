import MathIR.YM.WilsonDoubledCubeCovarianceBound

/-!
# The sharp cube seed holds at every side on a fixed strong-coupling interval

On the actual normalized periodic Wilson cube partition, for every bare coupling
`0 ≤ β ≤ 1/16000` and **every** side `L ≥ 2`,

    cubeDeficit L β = 16 log Z_L(β) − log Z_{2L}(β) ≤ 17 · 73728 · β² = 1253376 β² ≤ 1/200.

This is the sharp-seed (`1/200`) analogue of
`WilsonDoubledCubeCovarianceBound.signed_covariance_all_sides`, which gives the weaker seed
`1/30000` on the narrower interval `β ≤ 1/200000`. The window is `12.5×` wider.

The cube-doubling criterion used here is the 4D SU(2) transcription of the 2D O(4)/O(3)
sigma-model finite-volume criterion (OpenAI O(4) preprint, 2026-09-23, eq. (2.8), Prop. 2.2;
O(3) continuum paper, 2026-10-04, Lemma 8.2, Prop. 8.3); see `SU2WilsonBoxPurity`.

Mechanism (the strong-coupling base feeds the cube doubling itself; no new expansion):
1. `side_two_scaled`: `100 · cubeDeficit 2 β ≤ 7372800 β²` (from `side_two_deficit`, `≤ 73728 β²`).
2. `sharp_doubling_scaled`, `sharp_dyadic_decay`: under `cubeDeficit_doubling_sharp`
   (`seed ≤ 1/200 ⇒ d(2T) ≤ 100 d(T)²`), the scaled deficit `100·d` squares along each dyadic step.
3. `dyadic_sharp_from_two`: every dyadic side `2^k·2` has `100·d ≤ 7372800 β² ≤ 1/34`.
4. `cubeDeficit_le_quadratic_all_sides`: `intermediate_deficit` (`d(l) ≤ 16 d(T) + d(2T)`) and
   `dyadic_bracket` reach every side: `d(l) ≤ 17 · 73728 β²`.
5. `cubeSeed_sharp_all_sides`: `1253376 / 16000² < 1/200`.
6. `physicalGap_any_side_of_strong`: the seed can be placed at any side `L ≤ l`.

## What this does not establish
- Anything near the run. The matched run sits at `β > e^{13.5}/2 ≈ 3.6·10⁵`
  (`HistoryBarBarrier.run_beta_gt`); `1/16000` is about `5.8·10⁹` times smaller.
  It unifies the IR side (strong-coupling decay feeding cube doubling) and does not cross
  the crossover band; the matched-run cube seed (ledger `YM-November-cube-seed-on-matched-run`,
  `BasinEntryAtPhysicalScale`) stays open.
- It is not the `log Z` analogue of Pillar 1 (`abs_native_secondScore_doubled_le`, `t ≤ 1/36`)
  and gives no superexponential decay in `L`; reaching a KP-size window (`β ≤ 1/200`) would need
  a torus `log Z` cluster expansion, which is not in the corpus.
- The constants are not optimal (the base `73728 β²` is a range/Hoeffding bound).
- The November consumer `WilsonMatchedBoxSeed.matched_massGap_of_cubeSeed_sharp` is not invoked
  (yang_mills cone); only the math_ir seed-to-gap theorem is used.

`scope: "exploratory_research"`.
-/

set_option autoImplicit false

noncomputable section

open MathIR.YM.SU2WilsonBoxPurity MathIR.YM.WilsonDoubledCubeCovarianceBound
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2WilsonRectangularAllLinks

namespace MathIR.YM.CubeSeedSharpAllSides

/-- One sharp doubling step on the scaled deficit `100·d`: it squares. -/
theorem sharp_doubling_scaled {T : ℕ} (hT : 2 ≤ T) {β w : ℝ} (hβ : 0 ≤ β)
    (hw : w ≤ 1/2) (hbase : 100 * cubeDeficit T β ≤ w) :
    100 * cubeDeficit (2*T) β ≤ w^2 := by
  have h0 := cubeDeficit_nonneg hT hβ
  have hseed : cubeDeficit T β ≤ 1/200 := by linarith
  have hd := (cubeDeficit_doubling_sharp hT hβ hseed).2
  have hs := pow_le_pow_left₀ (mul_nonneg (by norm_num) h0) hbase 2
  nlinarith [hd, hs]

/-- Iterated sharp doubling: `100·d(2^j L) ≤ z^(2^j)`. -/
theorem sharp_dyadic_decay {L : ℕ} (hL : 2 ≤ L) {β z : ℝ} (hβ : 0 ≤ β)
    (hz0 : 0 ≤ z) (hz : z ≤ 1/2) (hbase : 100 * cubeDeficit L β ≤ z) (j : ℕ) :
    100 * cubeDeficit (2^j*L) β ≤ z^(2^j : ℕ) := by
  induction j with
  | zero => simpa using hbase
  | succ j ih =>
    have hT : 2 ≤ 2^j*L := hL.trans (Nat.le_mul_of_pos_left L (by positivity))
    have hpow : z^(2^j : ℕ) ≤ 1/2 :=
      (pow_le_pow_of_le_one hz0 (by linarith : z ≤ 1)
        (Nat.one_le_pow j 2 (by decide))).trans (by simpa using hz)
    have h := sharp_doubling_scaled hT hβ hpow ih
    rw [pow_succ', Nat.mul_assoc, show 2*2^j = 2^j*2 by omega, pow_mul]
    exact h

/-- Side-2 base, scaled: `100 · cubeDeficit 2 β ≤ 7372800 β²`. -/
theorem side_two_scaled {β : ℝ} (hβ : 0 ≤ β) :
    100 * cubeDeficit 2 β ≤ 7372800 * β^2 := by
  have h := side_two_deficit hβ
  have h2 : 100 * cubeDeficit 2 β ≤ 100 * (73728 * β^2) :=
    mul_le_mul_of_nonneg_left h (by norm_num)
  have h3 : (100 : ℝ) * (73728 * β^2) = 7372800 * β^2 := by ring
  rw [h3] at h2
  exact h2

/-- On the window, the scaled side-2 base is at most `1/34`. -/
theorem side_two_scaled_small {β : ℝ} (hβ : 0 ≤ β) (hsmall : β ≤ 1/16000) :
    7372800 * β^2 ≤ 1/34 := by
  have hsq : β ^ 2 ≤ (1 / 16000 : ℝ) ^ 2 := pow_le_pow_left₀ hβ hsmall 2
  have hnum : (7372800 : ℝ) * (1 / 16000) ^ 2 ≤ 1 / 34 := by norm_num
  calc (7372800 : ℝ) * β ^ 2
      ≤ 7372800 * (1 / 16000) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ ≤ 1 / 34 := hnum

/-- Every dyadic side `2^k·2` carries the side-2 scaled bound. -/
theorem dyadic_sharp_from_two {β : ℝ} (hβ : 0 ≤ β) (hsmall : β ≤ 1/16000) (k : ℕ) :
    100 * cubeDeficit (2^k*2) β ≤ 7372800 * β^2 := by
  have hz0 : 0 ≤ 7372800 * β^2 := by positivity
  have hzle : 7372800 * β^2 ≤ 1/34 := side_two_scaled_small hβ hsmall
  have hzhalf : 7372800 * β^2 ≤ 1/2 := hzle.trans (by norm_num)
  have hbase : 100 * cubeDeficit 2 β ≤ 7372800 * β^2 := side_two_scaled hβ
  have h := sharp_dyadic_decay (by decide : 2 ≤ 2) hβ hz0 hzhalf hbase k
  have hzpow : (7372800 * β^2)^(2^k : ℕ) ≤ 7372800 * β^2 := by
    simpa only [pow_one] using
      pow_le_pow_of_le_one hz0 (by linarith) (Nat.one_le_pow k 2 (by decide))
  exact h.trans hzpow

/-- Uniform-in-side quadratic bound: `cubeDeficit L β ≤ 17 · 73728 · β²` for every `L ≥ 2`. -/
theorem cubeDeficit_le_quadratic_all_sides {L : ℕ} (hL : 2 ≤ L) {β : ℝ}
    (hβ : 0 ≤ β) (hsmall : β ≤ 1/16000) :
    cubeDeficit L β ≤ 1253376 * β^2 := by
  obtain ⟨j, h₁, h₂⟩ := dyadic_bracket (L := 2) (by decide) hL
  have ht : 2 ≤ 2^j * 2 := Nat.le_mul_of_pos_left 2 (by positivity)
  have hi := intermediate_deficit ht h₁ h₂ hβ
  have hj := dyadic_sharp_from_two hβ hsmall j
  have hd := dyadic_sharp_from_two hβ hsmall (j+1)
  rw [pow_succ', Nat.mul_assoc] at hd
  linarith only [hi, hj, hd]

/-- **Sharp seed at every side.** For `0 ≤ β ≤ 1/16000` and every `L ≥ 2`, `cubeDeficit L β ≤ 1/200`. -/
theorem cubeSeed_sharp_all_sides {L : ℕ} (hL : 2 ≤ L) {β : ℝ}
    (hβ : 0 ≤ β) (hsmall : β ≤ 1/16000) :
    cubeDeficit L β ≤ 1/200 := by
  have h := cubeDeficit_le_quadratic_all_sides hL hβ hsmall
  have hsq : β^2 ≤ (1/16000 : ℝ)^2 := pow_le_pow_left₀ hβ hsmall 2
  have hbig : (1253376 : ℝ) * (1/16000 : ℝ)^2 ≤ 1/200 := by norm_num
  nlinarith

/-- The sharp seed feeds `physicalGap_of_cubeDeficit_sharp` at any side `L ≤ l`. -/
theorem physicalGap_any_side_of_strong {L l : ℕ} [NeZero l] (hL : 2 ≤ L) (hl : L ≤ l)
    {β a : ℝ} (hβ : 0 ≤ β) (ha : 0 < a) (hsmall : β ≤ 1/16000)
    (V : PrincipalEigenpair (spatialTorus3D l) β) :
    ∀ k : physPosIdx (spatialTorus3D l) hβ, k ≠ physZeroIdx (spatialTorus3D l) hβ V →
      Real.log 2 / (a*L) ≤ physExcitationEnergy (spatialTorus3D l) hβ V k / a := by
  exact physicalGap_of_cubeDeficit_sharp hL hl hβ ha
    (cubeSeed_sharp_all_sides hL hβ hsmall) V

end MathIR.YM.CubeSeedSharpAllSides
