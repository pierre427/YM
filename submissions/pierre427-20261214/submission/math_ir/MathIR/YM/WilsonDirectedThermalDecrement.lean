import MathIR.YM.SU2HighIncomingPlaquetteEndpoint

/-!
# Oriented marked thermal decrement

A reflected mark supplies squared matrix coefficients. They are nonnegative
and can be asymmetric. The signed first difference is positive only for
transitions to a smaller transfer eigenvalue. The upper bound pays those
with large outgoing energy by an outgoing decrement between two marked
periods with the incoming leg fixed. In that decrement the forward vacuum
launch is subtracted. The reversed orientation uses the adjoint mark.
-/

set_option autoImplicit false

namespace MathIR.YM.WilsonDirectedThermalDecrement

open MathIR.YM.SU2HighIncomingPlaquetteEndpoint (ratio_smoothing)

noncomputable section

variable {ι : Type*}

private def pairWeight (ρ : ι → ℝ) (c : ι → ι → ℝ) (p q : ℕ) (a : ι × ι) : ℝ :=
  ρ a.1 ^ p * (ρ a.2 ^ q * c a.1 a.2)

/-- The marked spectral numerator with its ordered incoming and outgoing legs. -/
def markedNumerator (ρ : ι → ℝ) (c : ι → ι → ℝ) (p q : ℕ) : ℝ :=
  ∑' i, ρ i ^ p * ∑' j, ρ j ^ q * c i j

/-- The marked numerator with both vacuum indices removed. -/
def excitedNumerator [DecidableEq ι] (ρ : ι → ℝ) (c : ι → ι → ℝ)
    (i₀ : ι) (p q : ℕ) : ℝ :=
  ∑' i, if i = i₀ then 0 else ρ i ^ p * ∑' j, if j = i₀ then 0 else ρ j ^ q * c i j

/-- The forward vacuum launch. An added diagonal vacuum entry cancels
from its decrement. -/
def forwardVacuumLaunch [DecidableEq ι] (ρ : ι → ℝ) (c : ι → ι → ℝ)
    (i₀ : ι) (q : ℕ) : ℝ :=
  ∑' j, if j = i₀ then 0 else ρ j ^ q * c i₀ j

private theorem pairWeight_nonneg {ρ : ι → ℝ} {c : ι → ι → ℝ}
    (hρ : ∀ i, 0 ≤ ρ i) (hc : ∀ i j, 0 ≤ c i j) (p q : ℕ) (a : ι × ι) :
    0 ≤ pairWeight ρ c p q a :=
  mul_nonneg (pow_nonneg (hρ _) _) (mul_nonneg (pow_nonneg (hρ _) _) (hc _ _))

private theorem pairWeight_summable_left {ρ : ι → ℝ} {c : ι → ι → ℝ} {B : ℝ}
    (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i ≤ 1)
    (hρsum : Summable (fun i => ρ i ^ 2)) (hc : ∀ i j, 0 ≤ c i j)
    (hrow : ∀ i, Summable (c i)) (hrowB : ∀ i, ∑' j, c i j ≤ B)
    {p q : ℕ} (hp : 2 ≤ p) : Summable (pairWeight ρ c p q) := by
  have hrow' (i : ι) : Summable (fun j => ρ j ^ q * c i j) :=
    (hrow i).of_nonneg_of_le (fun j => mul_nonneg (pow_nonneg (hρ0 j) _) (hc _ _))
      fun j => mul_le_of_le_one_left (hc _ _) (pow_le_one₀ (hρ0 j) (hρ1 j))
  have hout : Summable (fun i => ρ i ^ p * ∑' j, ρ j ^ q * c i j) := by
    apply (hρsum.mul_right B).of_nonneg_of_le
    · intro i
      exact mul_nonneg (pow_nonneg (hρ0 i) _) (tsum_nonneg fun j =>
        mul_nonneg (pow_nonneg (hρ0 j) _) (hc _ _))
    · intro i
      have hweight := (hrow' i).tsum_le_tsum
        (fun j => mul_le_of_le_one_left (hc _ _) (pow_le_one₀ (hρ0 j) (hρ1 j))) (hrow i)
      exact mul_le_mul (pow_le_pow_of_le_one (hρ0 i) (hρ1 i) hp)
        (hweight.trans (hrowB i))
        (tsum_nonneg fun j => mul_nonneg (pow_nonneg (hρ0 j) _) (hc _ _))
        (pow_nonneg (hρ0 i) _)
  apply (summable_prod_of_nonneg (pairWeight_nonneg hρ0 hc p q)).mpr
  refine ⟨fun i => (hrow' i).mul_left (ρ i ^ p), ?_⟩
  simpa only [pairWeight, tsum_mul_left] using hout

private theorem pairWeight_summable {ρ : ι → ℝ} {c : ι → ι → ℝ} {B : ℝ}
    (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i ≤ 1)
    (hρsum : Summable (fun i => ρ i ^ 2)) (hc : ∀ i j, 0 ≤ c i j)
    (hrow : ∀ i, Summable (c i)) (hrowB : ∀ i, ∑' j, c i j ≤ B)
    (hcol : ∀ j, Summable (fun i => c i j)) (hcolB : ∀ j, ∑' i, c i j ≤ B)
    {p q : ℕ} (hleg : 2 ≤ p ∨ 2 ≤ q) : Summable (pairWeight ρ c p q) := by
  rcases hleg with hp | hq
  · exact pairWeight_summable_left hρ0 hρ1 hρsum hc hrow hrowB hp
  · have h := pairWeight_summable_left (c := fun i j => c j i) (q := p)
      hρ0 hρ1 hρsum (fun i j => hc j i) hcol hcolB hq
    have he : pairWeight ρ c p q = pairWeight ρ (fun i j => c j i) q p ∘ Prod.swap := by
      funext a
      dsimp only [Function.comp_apply, pairWeight, Prod.fst_swap, Prod.snd_swap]
      ring
    rw [he]
    exact h.comp_injective Prod.swap_injective

private theorem numerator_eq_sum {ρ : ι → ℝ} {c : ι → ι → ℝ} {p q : ℕ}
    (hs : Summable (pairWeight ρ c p q)) :
    markedNumerator ρ c p q = ∑' a, pairWeight ρ c p q a := by
  rw [hs.tsum_prod]
  simp only [markedNumerator, pairWeight, tsum_mul_left]

private def excitedPair [DecidableEq ι] (ρ : ι → ℝ) (c : ι → ι → ℝ)
    (i₀ : ι) (p q : ℕ) (a : ι × ι) : ℝ :=
  if a.1 = i₀ ∨ a.2 = i₀ then 0 else pairWeight ρ c p q a

private theorem excitedPair_nonneg [DecidableEq ι] {ρ : ι → ℝ} {c : ι → ι → ℝ}
    (hρ : ∀ i, 0 ≤ ρ i) (hc : ∀ i j, 0 ≤ c i j) {i₀ : ι} {p q : ℕ} (a : ι × ι) :
    0 ≤ excitedPair ρ c i₀ p q a := by
  unfold excitedPair
  split
  · exact le_rfl
  · exact pairWeight_nonneg hρ hc _ _ _

private theorem excitedPair_summable [DecidableEq ι] {ρ : ι → ℝ} {c : ι → ι → ℝ}
    (hρ : ∀ i, 0 ≤ ρ i) (hc : ∀ i j, 0 ≤ c i j) {i₀ : ι} {p q : ℕ}
    (hs : Summable (pairWeight ρ c p q)) : Summable (excitedPair ρ c i₀ p q) :=
  hs.of_nonneg_of_le (excitedPair_nonneg hρ hc) fun a => by
    unfold excitedPair
    split
    · exact pairWeight_nonneg hρ hc _ _ _
    · exact le_rfl

private theorem excitedNumerator_eq_sum [DecidableEq ι] {ρ : ι → ℝ} {c : ι → ι → ℝ}
    {i₀ : ι} {p q : ℕ} (hs : Summable (excitedPair ρ c i₀ p q)) :
    excitedNumerator ρ c i₀ p q = ∑' a, excitedPair ρ c i₀ p q a := by
  rw [hs.tsum_prod]
  unfold excitedNumerator
  apply tsum_congr
  intro i
  by_cases hi : i = i₀
  · simp [excitedPair, hi]
  · simp only [hi, if_false, excitedPair, false_or, pairWeight]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro j
    split_ifs <;> simp

private theorem forwardFactor {x y : ℝ} (hx : 0 < x) {L k : ℕ} (hk : k ≤ L) :
    x^(L-k) * y^k = x^L * (y/x)^k := by
  rw [div_pow, ← mul_div_assoc]
  apply (eq_div_iff (pow_ne_zero _ (ne_of_gt hx))).mpr
  calc
    _ = (x^(L-k) * x^k) * y^k := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hk]

private theorem high_outgoing_le_decrement {x q : ℝ} (hx0 : 0 ≤ x) (hxq : x ≤ q)
    (hq0 : 0 ≤ q) (hq1 : q < 1) {Q d u : ℕ} (hQu : Q ≤ u) (hd : 0 < d) :
    x^u ≤ (q^(u-Q) / (1-q^d)) * (x^Q - x^(Q+d)) := by
  have hden : 0 < 1-q^d := sub_pos.mpr (pow_lt_one₀ hq0 hq1 (Nat.ne_of_gt hd))
  have hbound : x^u ≤ q^(u-Q) * x^Q := by
    calc
      x^u = x^(u-Q) * x^Q := by rw [← pow_add, Nat.sub_add_cancel hQu]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hxq _) (pow_nonneg hx0 _)
  have hgap : 1-q^d ≤ 1-x^d := sub_le_sub_left (pow_le_pow_left₀ hx0 hxq _) 1
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hden).mpr
  calc
    _ ≤ (q^(u-Q) * x^Q) * (1-x^d) :=
      mul_le_mul hbound hgap hden.le
        (mul_nonneg (pow_nonneg hq0 _) (pow_nonneg hx0 _))
    _ = _ := by rw [pow_add x Q d]; ring

private theorem forwardDifference_pointwise {x y q : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    {L k s k₀ A Q d u : ℕ} (hfit : k+s < L) (hk₀ : k₀ ≤ k)
    (hAu : A ≤ L-u) (hQu : Q ≤ u) (hu : u ≤ k) (hd : 0 < d) :
    x^(L-k) * y^k - x^(L-(k+s)) * y^(k+s) ≤
      (1-q^s) * (x^(L-k₀) * y^k₀) +
        ((s : ℝ) / (((k-u : ℕ) : ℝ)+1)) * (q^(u-Q)/(1-q^d)) *
          (x^A * (y^Q-y^(Q+d))) := by
  let C := ((s : ℝ) / (((k-u : ℕ) : ℝ)+1)) * (q^(u-Q)/(1-q^d))
  have hqweight : 0 ≤ 1-q^s := sub_nonneg.mpr (pow_le_one₀ hq0 hq1.le)
  have hden : 0 < 1-q^d := sub_pos.mpr (pow_lt_one₀ hq0 hq1 (Nat.ne_of_gt hd))
  have hC : 0 ≤ C :=
    mul_nonneg (by positivity) (div_nonneg (pow_nonneg hq0 _) hden.le)
  have hdec : 0 ≤ y^Q-y^(Q+d) := sub_nonneg.mpr
    (pow_le_pow_of_le_one hy0 hy1 (Nat.le_add_right _ _))
  have hlow0 : 0 ≤ (1-q^s) * (x^(L-k₀) * y^k₀) :=
    mul_nonneg hqweight (mul_nonneg (pow_nonneg hx0 _) (pow_nonneg hy0 _))
  have hhigh0 : 0 ≤ C * (x^A * (y^Q-y^(Q+d))) :=
    mul_nonneg hC (mul_nonneg (pow_nonneg hx0 _) hdec)
  change _ ≤ _ + C * _
  rcases hx0.eq_or_lt with hzero | hx
  · rw [hzero.symm, zero_pow (by omega : L-k ≠ 0), zero_pow (by omega : L-(k+s) ≠ 0),
      zero_mul, zero_mul, sub_zero]
    simpa only [← hzero] using add_nonneg hlow0 hhigh0
  let r := y/x
  have hr0 : 0 ≤ r := div_nonneg hy0 hx.le
  have hshift (j : ℕ) (hj : j ≤ L) : x^(L-j) * y^j = x^L*r^j :=
    forwardFactor hx hj
  rw [hshift k (by omega), hshift (k+s) (by omega), pow_add]
  have hfactor : x^L*r^k - x^L*(r^k*r^s) = x^L*(r^k*(1-r^s)) := by ring
  rw [hfactor]
  by_cases hr1 : r ≤ 1
  · by_cases hyq : y ≤ q
    · have hratio := ratio_smoothing hr0 hr1 (k-u) s
      have hpre : x^L*r^u ≤ x^A*y^u := by
        rw [← hshift u (by omega)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx0 hx1 hAu) (pow_nonneg hy0 _)
      have hy := high_outgoing_le_decrement hy0 hyq hq0 hq1 hQu hd
      have hpre' : x^L*r^u ≤ x^A*((q^(u-Q)/(1-q^d))*(y^Q-y^(Q+d))) :=
        hpre.trans (mul_le_mul_of_nonneg_left hy (pow_nonneg hx0 _))
      have hshiftK : k = u+(k-u) := by omega
      have hh : x^L*(r^k*(1-r^s)) ≤ C * (x^A*(y^Q-y^(Q+d))) := by
        calc
          _ = (x^L*r^u)*(r^(k-u)*(1-r^s)) := by
            conv_lhs => rw [show r^k = r^u*r^(k-u) by rw [←pow_add, ←hshiftK]]
            ring
          _ ≤ (x^A*((q^(u-Q)/(1-q^d))*(y^Q-y^(Q+d)))) *
              ((s : ℝ) / (((k-u : ℕ) : ℝ)+1)) :=
            mul_le_mul hpre' hratio
              (mul_nonneg (pow_nonneg hr0 _) (sub_nonneg.mpr (pow_le_one₀ hr0 hr1)))
              (mul_nonneg (pow_nonneg hx0 _) (mul_nonneg
                (div_nonneg (pow_nonneg hq0 _) hden.le) hdec))
          _ = _ := by dsimp only [C]; ring
      exact hh.trans (le_add_of_nonneg_left hlow0)
    · have hqr : q ≤ r := (le_of_lt (lt_of_not_ge hyq)).trans
        ((le_div_iff₀ hx).mpr (mul_le_of_le_one_right hy0 hx1))
      have hret : 1-r^s ≤ 1-q^s := sub_le_sub_left (pow_le_pow_left₀ hq0 hqr _) 1
      have hrep : r^k ≤ r^k₀ := pow_le_pow_of_le_one hr0 hr1 hk₀
      have hp : r^k*(1-r^s) ≤ r^k₀*(1-q^s) :=
        mul_le_mul hrep hret (sub_nonneg.mpr (pow_le_one₀ hr0 hr1)) (pow_nonneg hr0 _)
      rw [hshift k₀ (by omega)]
      have hh : x^L*(r^k*(1-r^s)) ≤ (1-q^s)*(x^L*r^k₀) :=
        (mul_le_mul_of_nonneg_left hp (pow_nonneg hx0 _)).trans_eq (by ring)
      exact hh.trans (le_add_of_nonneg_right hhigh0)
  · exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hx0 _)
      (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hr0 _)
        (sub_nonpos.mpr (one_le_pow₀ (le_of_not_ge hr1))))).trans (add_nonneg hlow0 hhigh0)

/-- Subtracting the forward vacuum launch from the measured outgoing
decrement leaves precisely the excited-excited difference. The reversed
vacuum launch is independent of the outgoing leg and cancels. -/
private theorem outgoingDecrement_sub_launch_eq_excited [DecidableEq ι]
    {ρ : ι → ℝ} {c : ι → ι → ℝ} {i₀ : ι}
    (hρ : ∀ i, 0 ≤ ρ i) (hunit : ρ i₀ = 1) (hc : ∀ i j, 0 ≤ c i j)
    {A Q d : ℕ} (hs : Summable (pairWeight ρ c A Q))
    (hs' : Summable (pairWeight ρ c A (Q+d))) :
    markedNumerator ρ c A Q - markedNumerator ρ c A (Q+d) -
      (forwardVacuumLaunch ρ c i₀ Q - forwardVacuumLaunch ρ c i₀ (Q+d)) =
    excitedNumerator ρ c i₀ A Q - excitedNumerator ρ c i₀ A (Q+d) := by
  classical
  have hsE := excitedPair_summable hρ hc (i₀ := i₀) hs
  have hsE' := excitedPair_summable hρ hc (i₀ := i₀) hs'
  let V (q : ℕ) (a : ι × ι) := if a.1 = i₀ then
    if a.2 = i₀ then 0 else ρ a.2 ^ q * c i₀ a.2 else 0
  have hv(q : ℕ) (h : Summable (pairWeight ρ c A q)) : Summable (V q) :=
    h.of_nonneg_of_le (fun a => by
      dsimp only [V]
      split_ifs <;> first | exact le_rfl | exact mul_nonneg (pow_nonneg (hρ _) _) (hc _ _))
      (fun a => by
        dsimp only [V]
        by_cases hi : a.1 = i₀
        · simp only [if_pos hi]
          split_ifs <;> first | exact pairWeight_nonneg hρ hc _ _ _ |
            simp only [pairWeight, hi, hunit, one_pow, one_mul, le_refl]
        · rw [if_neg hi]
          exact pairWeight_nonneg hρ hc _ _ _)
  have hvEq (q : ℕ) (h : Summable (pairWeight ρ c A q)) :
      (∑' a, V q a) = forwardVacuumLaunch ρ c i₀ q := by
    rw [(hv q h).tsum_prod]
    have hrowEq (i : ι) : (∑' j, V q (i,j)) =
        if i = i₀ then forwardVacuumLaunch ρ c i₀ q else 0 := by
      by_cases hi : i = i₀ <;> simp only [V, hi, if_true, if_false, forwardVacuumLaunch, tsum_zero]
    simp_rw [hrowEq]
    exact tsum_ite_eq i₀ _
  have hexact (a : ι × ι) :
      pairWeight ρ c A Q a - pairWeight ρ c A (Q+d) a =
        (excitedPair ρ c i₀ A Q a - excitedPair ρ c i₀ A (Q+d) a) +
          (V Q a - V (Q+d) a) := by
    by_cases hi : a.1 = i₀ <;> by_cases hj : a.2 = i₀ <;>
      simp [excitedPair, V, pairWeight, hi, hj, hunit]
  rw [numerator_eq_sum hs, numerator_eq_sum hs', excitedNumerator_eq_sum hsE,
    excitedNumerator_eq_sum hsE', ← hvEq Q hs, ← hvEq (Q+d) hs']
  have he : (∑' a, (pairWeight ρ c A Q a - pairWeight ρ c A (Q+d) a)) =
      ∑' a, ((excitedPair ρ c i₀ A Q a - excitedPair ρ c i₀ A (Q+d) a) +
        (V Q a - V (Q+d) a)) := tsum_congr hexact
  rw [hs.tsum_sub hs', (hsE.sub hsE').tsum_add ((hv Q hs).sub (hv (Q+d) hs')),
    hsE.tsum_sub hsE', (hv Q hs).tsum_sub (hv (Q+d) hs')] at he
  linarith only [he]

/-- The signed excited first difference is bounded by the positive-lag
numerator times its low-energy factor, plus an outgoing decrement
corrected by the actual stationary vacuum launch. The incoming leg of
the reference cylinders stays fixed. -/
theorem excitedFirstDiff_le_positiveAnchor_add_outgoingDecrement [DecidableEq ι]
    {ρ : ι → ℝ} {c : ι → ι → ℝ} {B : ℝ} {i₀ : ι}
    (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i ≤ 1) (hunit : ρ i₀ = 1)
    (hρsum : Summable (fun i => ρ i ^ 2)) (hc : ∀ i j, 0 ≤ c i j)
    (hrow : ∀ i, Summable (c i)) (hrowB : ∀ i, ∑' j, c i j ≤ B)
    (hcol : ∀ j, Summable (fun i => c i j)) (hcolB : ∀ j, ∑' i, c i j ≤ B)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {L k s k₀ A Q d u : ℕ} (hfit : k+s+2 ≤ L) (hk₀ : k₀ ≤ k)
    (hAu : A ≤ L-u) (hQu : Q ≤ u) (hu : u ≤ k) (hd : 0 < d)
    (hRef : 2 ≤ A ∨ 2 ≤ Q) :
    excitedNumerator ρ c i₀ (L-k) k - excitedNumerator ρ c i₀ (L-(k+s)) (k+s) ≤
      (1-q^s) * markedNumerator ρ c (L-k₀) k₀ +
        ((s : ℝ) / (((k-u : ℕ) : ℝ)+1)) * (q^(u-Q)/(1-q^d)) *
          (markedNumerator ρ c A Q - markedNumerator ρ c A (Q+d) -
            (forwardVacuumLaunch ρ c i₀ Q - forwardVacuumLaunch ρ c i₀ (Q+d))) := by
  let e := excitedPair ρ c i₀
  let C := ((s : ℝ) / (((k-u : ℕ) : ℝ)+1)) * (q^(u-Q)/(1-q^d))
  have hL : 0 ≤ 1-q^s := sub_nonneg.mpr (pow_le_one₀ hq0 hq1.le)
  have hs {p b : ℕ} (h : 2 ≤ p ∨ 2 ≤ b) : Summable (pairWeight ρ c p b) :=
    pairWeight_summable hρ0 hρ1 hρsum hc hrow hrowB hcol hcolB h
  have hsK := excitedPair_summable hρ0 hc (i₀ := i₀) (hs (b := k) (Or.inl (show 2 ≤ L-k by omega)))
  have hsK' := excitedPair_summable hρ0 hc (i₀ := i₀)
    (hs (b := k+s) (Or.inl (show 2 ≤ L-(k+s) by omega)))
  have hsAnchor := hs (b := k₀) (Or.inl (show 2 ≤ L-k₀ by omega))
  have hsQ := hs hRef
  have hsQ' := hs (b := Q+d) (hRef.imp id (fun h => h.trans (Nat.le_add_right _ _)))
  have hsE := excitedPair_summable hρ0 hc (i₀ := i₀) hsQ
  have hsE' := excitedPair_summable hρ0 hc (i₀ := i₀) hsQ'
  have hpoint (b : ι × ι) :
      e (L-k) k b - e (L-(k+s)) (k+s) b ≤
        (1-q^s) * pairWeight ρ c (L-k₀) k₀ b + C * (e A Q b - e A (Q+d) b) := by
    by_cases hv : b.1 = i₀ ∨ b.2 = i₀
    · change excitedPair ρ c i₀ (L-k) k b - excitedPair ρ c i₀ (L-(k+s)) (k+s) b ≤ _
      simp only [e, excitedPair, if_pos hv, sub_self, mul_zero, add_zero]
      exact mul_nonneg hL (pairWeight_nonneg hρ0 hc _ _ _)
    have h := forwardDifference_pointwise (hρ0 b.1) (hρ1 b.1) (hρ0 b.2) (hρ1 b.2)
      hq0 hq1 (by omega : k+s<L) hk₀ hAu hQu hu hd
    have hh := mul_le_mul_of_nonneg_right h (hc b.1 b.2)
    dsimp only [e, excitedPair, pairWeight]
    simp only [if_neg hv]
    let x := ρ b.1
    let y := ρ b.2
    let w := c b.1 b.2
    change x^(L-k)*(y^k*w) - x^(L-(k+s))*(y^(k+s)*w) ≤
      (1-q^s)*(x^(L-k₀)*(y^k₀*w)) + C*(x^A*(y^Q*w)-x^A*(y^(Q+d)*w))
    calc
      _ = (x^(L-k)*y^k - x^(L-(k+s))*y^(k+s))*w := by ring
      _ ≤ ((1-q^s)*(x^(L-k₀)*y^k₀) + C*(x^A*(y^Q-y^(Q+d))))*w := hh
      _ = _ := by ring
  have hsum := (hsK.sub hsK').tsum_le_tsum hpoint
    ((hsAnchor.mul_left (1-q^s)).add ((hsE.sub hsE').mul_left C))
  rw [hsK.tsum_sub hsK', (hsAnchor.mul_left (1-q^s)).tsum_add ((hsE.sub hsE').mul_left C),
    tsum_mul_left, tsum_mul_left, hsE.tsum_sub hsE'] at hsum
  rw [excitedNumerator_eq_sum hsK, excitedNumerator_eq_sum hsK', numerator_eq_sum hsAnchor,
    outgoingDecrement_sub_launch_eq_excited hρ0 hunit hc hsQ hsQ',
    excitedNumerator_eq_sum hsE, excitedNumerator_eq_sum hsE']
  exact hsum

end

end MathIR.YM.WilsonDirectedThermalDecrement

#print axioms MathIR.YM.WilsonDirectedThermalDecrement.excitedFirstDiff_le_positiveAnchor_add_outgoingDecrement
