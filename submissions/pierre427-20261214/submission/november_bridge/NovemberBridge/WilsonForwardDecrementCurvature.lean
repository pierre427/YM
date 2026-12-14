import NovemberBridge.WilsonFourMarkPressure
import NovemberBridge.WilsonBareTemporalDecrement
import NovemberBridge.WilsonNativeSlabSignedContrast
import MathIR.YM.SU2HighIncomingPlaquetteEndpoint

/-!
# Temporal pressure and marked curvature for the Wilson decrement

An incoming Boltzmann loss pays the bare local pressure contribution.
The residual depends on the change between the two excitation energies
and is bounded by a corrected second difference on the original cylinder.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.WilsonForwardDecrementCurvature

open ReflectedSlabTransferTrace WilsonFourMarkPressure
open WilsonThermalTransitionWindow WilsonComplexSlabThermalDecrement
open WilsonMeshFirstThermalPressure

section Spectral

variable {ι : Type} [DecidableEq ι] (D : SpectralPairData ι)

private def blockWeight (p q : ℕ) (a : ι × ι) : ℝ :=
  if a.1 = D.i₀ ∨ a.2 = D.i₀ then 0 else
    D.ρ a.1 ^ p * (D.ρ a.2 ^ q * D.c a.1 a.2)

private theorem blockWeight_nonneg (p q : ℕ) (a : ι × ι) : 0 ≤ blockWeight D p q a := by
  unfold blockWeight
  split_ifs
  · rfl
  · exact mul_nonneg (D.pow_nonneg' a.1 _) (mul_nonneg (D.pow_nonneg' a.2 _) (D.c_nonneg _ _))

private theorem blockWeight_row (p q : ℕ) (i : ι) :
    (∑' j, blockWeight D p q (i,j)) = if i = D.i₀ then 0 else D.ρ i ^ p * D.exRow q i := by
  by_cases hi : i = D.i₀
  · simp [blockWeight, hi]
  · simp only [blockWeight, hi, false_or, if_false, SpectralPairData.exRow, ← tsum_mul_left]
    apply tsum_congr
    intro j
    by_cases hj : j = D.i₀ <;> simp [hj]

private theorem bss_summable {p : ℕ} (hp : 2 ≤ p) (q : ℕ) :
    Summable (fun i => if i = D.i₀ then 0 else D.ρ i ^ p * D.exRow q i) :=
  D.summable_ite (fun i => mul_nonneg (D.pow_nonneg' i _) (D.exRow_nonneg _ _))
    (((D.summable_pow hp).mul_right D.B).of_nonneg_of_le
      (fun i => mul_nonneg (D.pow_nonneg' i _) (D.exRow_nonneg _ _))
      (fun i => mul_le_mul_of_nonneg_left (D.exRow_le _ _) (D.pow_nonneg' i _)))

private theorem blockWeight_summable {p : ℕ} (hp : 2 ≤ p) (q : ℕ) :
    Summable (blockWeight D p q) := by
  apply (summable_prod_of_nonneg (blockWeight_nonneg D p q)).mpr
  refine ⟨fun i => ?_, ?_⟩
  · apply ((D.summable_row_pow q i).mul_left (D.ρ i ^ p)).of_nonneg_of_le
      (fun j => blockWeight_nonneg D p q (i,j))
    intro j
    unfold blockWeight
    split_ifs
    · exact mul_nonneg (D.pow_nonneg' i _) (mul_nonneg (D.pow_nonneg' j _) (D.c_nonneg i j))
    · rfl
  · simpa only [blockWeight_row] using bss_summable D hp q

private theorem bss_eq_sum_pair {p : ℕ} (hp : 2 ≤ p) (q : ℕ) :
    D.bss p q = ∑' a, blockWeight D p q a := by
  rw [(blockWeight_summable D hp q).tsum_prod]
  unfold SpectralPairData.bss
  exact tsum_congr fun i => (blockWeight_row D p q i).symm

private def incomingLoss (p q d : ℕ) : ℝ :=
  ∑' i, if i = D.i₀ then 0 else D.ρ i ^ p * (1-D.ρ i^d) * D.exRow q i

private theorem incomingLoss_eq_sum_pair {p : ℕ} (hp : 2 ≤ p) (q d : ℕ) :
    incomingLoss D p q d = ∑' a, blockWeight D p q a * (1-D.ρ a.1^d) := by
  have h : Summable (fun a : ι × ι => blockWeight D p q a * (1-D.ρ a.1^d)) :=
    (blockWeight_summable D hp q).of_nonneg_of_le
      (fun a => mul_nonneg (blockWeight_nonneg D p q a) (sub_nonneg.mpr (D.pow_le_one' _ _)))
      (fun a => mul_le_of_le_one_right (blockWeight_nonneg D p q a)
        (sub_le_self _ (D.pow_nonneg' _ _)))
  rw [h.tsum_prod]
  unfold incomingLoss
  apply tsum_congr
  intro i
  change (if i = D.i₀ then 0 else D.ρ i ^ p * (1-D.ρ i^d) * D.exRow q i) =
    ∑' j, blockWeight D p q (i,j) * (1-D.ρ i^d)
  rw [tsum_mul_right, blockWeight_row]
  by_cases hi : i = D.i₀
  · simp [hi]
  · simp only [if_neg hi]
    ring

private theorem incomingLoss_le_sqrt_quadratic {r n p : ℕ} (hr : 2 ≤ r) (hn : 2 ≤ n)
    (hp : r+n = 2*p) (q d : ℕ) :
    incomingLoss D p q d ≤
      Real.sqrt (∑' i, D.ρ i ^ r * (1-D.ρ i^d)^2) *
        Real.sqrt (diagonalSquare D n q) := by
  let u (i : ι) : ℝ := Real.sqrt (D.ρ i ^ r) * (1-D.ρ i ^ d)
  let v (i : ι) : ℝ := Real.sqrt (D.ρ i ^ n) * D.inner q i
  let a (i : ι) : ℝ := D.ρ i ^ r - D.ρ i ^ (r+d)
  have hA (i : ι) : a i = D.ρ i ^ r * (1-D.ρ i ^ d) := by
    dsimp [a]
    rw [pow_add]
    ring
  have ha := (D.summable_pow hr).sub (D.summable_pow (by omega : 2 ≤ r+d))
  have hu₀ (i : ι) : 0 ≤ u i :=
    mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr (D.pow_le_one' i _))
  have hv₀ (i : ι) : 0 ≤ v i := mul_nonneg (Real.sqrt_nonneg _) (D.inner_nonneg _ _)
  have hu_le (i : ι) : u i ^ 2 ≤ a i := by
    rw [hA, show u i = _ from rfl, mul_pow, Real.sq_sqrt (D.pow_nonneg' i _)]
    apply mul_le_mul_of_nonneg_left _ (D.pow_nonneg' i _)
    have h₀ := sub_nonneg.mpr (D.pow_le_one' i d)
    have h₁ := sub_le_self 1 (D.pow_nonneg' i d)
    nlinarith only [mul_nonneg h₀ (sub_nonneg.mpr h₁)]
  have hv_eq (i : ι) : v i ^ 2 = D.ρ i ^ n * (D.inner q i)^2 := by
    rw [show v i = _ from rfl, mul_pow, Real.sq_sqrt (D.pow_nonneg' i _)]
  have hu := ha.of_nonneg_of_le (fun i => sq_nonneg (u i)) hu_le
  have hv : Summable (fun i => v i ^ 2) := by
    apply (((D.summable_pow hn).mul_right (D.B^2)).of_nonneg_of_le
      (fun i => sq_nonneg (v i)))
    intro i
    rw [hv_eq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (D.inner_nonneg q i) (D.inner_le q i) 2)
      (D.pow_nonneg' i n)
  have h := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two hu₀ hv₀
    (show Summable (fun i => u i ^ (2 : ℝ)) from by simpa [Real.rpow_natCast] using hu)
    (show Summable (fun i => v i ^ (2 : ℝ)) from by simpa [Real.rpow_natCast] using hv)
  have hlu (i : ι) : u i * v i = D.ρ i ^ p * (1-D.ρ i ^ d) * D.inner q i := by
    dsimp [u,v]
    rw [show Real.sqrt (D.ρ i ^ r)*(1-D.ρ i^d)*(Real.sqrt (D.ρ i ^ n)*D.inner q i) =
        (Real.sqrt (D.ρ i ^ r)*Real.sqrt (D.ρ i ^ n))*((1-D.ρ i^d)*D.inner q i) by ring,
      ← Real.sqrt_mul (D.pow_nonneg' i _), ← pow_add, hp,
      show 2*p = p*2 by omega, pow_mul, Real.sqrt_sq (D.pow_nonneg' i _)]
    ring
  have hsumIn : Summable (fun i => if i = D.i₀ then 0 else D.ρ i^p * (1-D.ρ i^d) * D.exRow q i) := by
    apply (bss_summable D (by omega : 2 ≤ p) q).of_nonneg_of_le
    · intro i
      split_ifs
      · rfl
      · positivity [D.pow_nonneg' i p, sub_nonneg.mpr (D.pow_le_one' i d), D.exRow_nonneg q i]
    · intro i
      split_ifs
      · rfl
      · exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (D.pow_nonneg' i _) (sub_le_self _ (D.pow_nonneg' i _)))
          (D.exRow_nonneg _ _)
  calc
    _ ≤ ∑' i, u i * v i := hsumIn.tsum_le_tsum (fun i => by
      rw [hlu]
      by_cases hi : i = D.i₀
      · simp [hi, D.ρ_i₀]
      · simp only [if_neg hi]
        exact mul_le_mul_of_nonneg_left (D.exRow_le_inner q i)
          (mul_nonneg (D.pow_nonneg' i _) (sub_nonneg.mpr (D.pow_le_one' i _)))) h.1
    _ ≤ Real.sqrt (∑' i, u i^2) * Real.sqrt (diagonalSquare D n q) := by
      have hu_s : (∑' i, u i ^ (2 : ℝ)) = ∑' i, u i ^ (2 : ℕ) :=
        tsum_congr fun i => Real.rpow_natCast (u i) 2
      have hv_s : (∑' i, v i ^ (2 : ℝ)) = diagonalSquare D n q :=
        tsum_congr fun i => (Real.rpow_natCast (v i) 2).trans (hv_eq i)
      simpa only [← Real.sqrt_eq_rpow, hu_s, hv_s] using h.2
    _ = _ := by
      congr 1
      apply congrArg Real.sqrt
      exact tsum_congr (fun i => by
        rw [show u i = _ from rfl, mul_pow, Real.sq_sqrt (D.pow_nonneg' i _)])

private theorem incomingLoss_le_sqrt {r n p : ℕ} (hr : 2 ≤ r) (hn : 2 ≤ n)
    (hp : r+n = 2*p) (q d : ℕ) :
    incomingLoss D p q d ≤
      Real.sqrt ((∑' i, D.ρ i ^ r) - (∑' i, D.ρ i ^ (r+d))) *
        Real.sqrt (diagonalSquare D n q) := by
  refine (incomingLoss_le_sqrt_quadratic D hr hn hp q d).trans ?_
  apply mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  have hs := (D.summable_pow hr).sub (D.summable_pow (by omega : 2 ≤ r+d))
  rw [← (D.summable_pow hr).tsum_sub (D.summable_pow (by omega : 2 ≤ r+d))]
  have h (i : ι) : D.ρ i^r*(1-D.ρ i^d)^2 ≤
      D.ρ i^r-D.ρ i^(r+d) := by
    rw [pow_add]
    have h₀ := sub_nonneg.mpr (D.pow_le_one' i d)
    have h₁ := sub_le_self 1 (D.pow_nonneg' i d)
    have hm := mul_le_of_le_one_right h₀ h₁
    have hh := mul_le_mul_of_nonneg_left hm (D.pow_nonneg' i r)
    nlinarith only [hh]
  have hsum := hs.of_nonneg_of_le (fun i => mul_nonneg (D.pow_nonneg' i _) (sq_nonneg _)) h
  exact hsum.tsum_le_tsum h hs

/-- The corrected curvature retains only the excited-to-excited part. -/
private def curvature (p q d : ℕ) : ℝ :=
  D.bss p q - 2*D.bss (p-d) (q+d) + D.bss (p-2*d) (q+2*d)

private theorem outgoing_le_incoming_add_curvature {p d : ℕ} (hp : 2*d+2 ≤ p)
    (q : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    D.bss p q - D.bss p (q+d) ≤
      incomingLoss D p q d + τ * D.bss p q + curvature D p q d / (4*τ) := by
  have hp₀ : 2 ≤ p := by omega
  have hp₁ : 2 ≤ p-d := by omega
  have hp₂ : 2 ≤ p-2*d := by omega
  let A := blockWeight D p q
  let B := blockWeight D p (q+d)
  let C := blockWeight D (p-d) (q+d)
  let E := blockWeight D (p-2*d) (q+2*d)
  let I (a : ι × ι) := A a * (1-D.ρ a.1^d)
  have hsA := blockWeight_summable D hp₀ q
  have hsB := blockWeight_summable D hp₀ (q+d)
  have hsC := blockWeight_summable D hp₁ (q+d)
  have hsE := blockWeight_summable D hp₂ (q+2*d)
  have hsI : Summable I := hsA.of_nonneg_of_le (fun a =>
      mul_nonneg (blockWeight_nonneg D p q a) (sub_nonneg.mpr (D.pow_le_one' _ _)))
    (fun a => mul_le_of_le_one_right (blockWeight_nonneg D p q a)
      (sub_le_self _ (D.pow_nonneg' _ _)))
  have hsum := (hsA.sub hsB).tsum_le_tsum
    (g := fun a => I a + τ*A a + (A a - 2*C a + E a)/(4*τ)) ?_
    ((hsI.add (hsA.mul_left τ)).add (((hsA.sub (hsC.mul_left 2)).add hsE).div_const (4*τ)))
  · unfold curvature
    simp only [bss_eq_sum_pair D hp₀, bss_eq_sum_pair D hp₁, bss_eq_sum_pair D hp₂,
      incomingLoss_eq_sum_pair D hp₀]
    rw [hsA.tsum_sub hsB, (hsI.add (hsA.mul_left τ)).tsum_add (((hsA.sub (hsC.mul_left 2)).add hsE).div_const (4*τ)),
      hsI.tsum_add (hsA.mul_left τ), tsum_div_const,
      (hsA.sub (hsC.mul_left 2)).tsum_add hsE, hsA.tsum_sub (hsC.mul_left 2),
      tsum_mul_left, tsum_mul_left] at hsum
    exact hsum
  · intro a
    simp only [I, A, C, E, blockWeight]
    by_cases hv : a.1 = D.i₀ ∨ a.2 = D.i₀
    · simp [hv]
    simp only [if_neg hv]
    let x := D.ρ a.1
    let y := D.ρ a.2
    let c := D.c a.1 a.2
    change x^p*(y^q*c)-x^p*(y^(q+d)*c) ≤
      x^p*(y^q*c)*(1-x^d) + τ*(x^p*(y^q*c)) +
        (x^p*(y^q*c) - 2*(x^(p-d)*(y^(q+d)*c)) +
          x^(p-2*d)*(y^(q+2*d)*c))/(4*τ)
    have hx : 0 ≤ x := D.ρ_nonneg _
    have hy : 0 ≤ y := D.ρ_nonneg _
    have hc : 0 ≤ c := D.c_nonneg _ _
    have hsmall : x^p ≤ x^(p-2*d) := pow_le_pow_of_le_one hx (D.ρ_le_one _) (by omega)
    have hcurv : x^p*(y^q*c) - 2*(x^(p-d)*(y^(q+d)*c)) +
          x^(p-2*d)*(y^(q+2*d)*c) = x^(p-2*d)*(y^q*c)*(x^d-y^d)^2 := by
      have hpow0 : x^p = x^(p-2*d)*(x^d*x^d) := calc
        _ = x^((p-2*d)+(d+d)) := congrArg (fun n : ℕ => x^n) (by omega)
        _ = _ := by simp only [pow_add]
      have hpow1 : x^(p-d) = x^(p-2*d)*x^d := calc
        _ = x^((p-2*d)+d) := congrArg (fun n : ℕ => x^n) (by omega)
        _ = _ := by simp only [pow_add]
      rw [hpow0, hpow1, show q+2*d = q+(d+d) by omega]
      simp only [pow_add]
      ring
    have hyoung : x^d-y^d ≤ τ+(x^d-y^d)^2/(4*τ) := by
      apply (sub_le_iff_le_add').mp
      apply (le_div_iff₀ (show 0 < 4*τ by positivity)).mpr
      nlinarith only [sq_nonneg (x^d-y^d-2*τ)]
    have hmul := mul_le_mul_of_nonneg_left hyoung
      (mul_nonneg (pow_nonneg hx p) (mul_nonneg (pow_nonneg hy q) hc))
    have hquad := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsmall
        (mul_nonneg (pow_nonneg hy q) hc)) (sq_nonneg (x^d-y^d)))
      (show 0 ≤ 4*τ by positivity)
    let a₀ := x^p*(y^q*c)
    let a₁ := x^(p-2*d)*(y^q*c)
    let e := x^d-y^d
    have hcost : a₀*e ≤ τ*a₀ + a₁*e^2/(4*τ) := by
      calc
        _ ≤ a₀*(τ+e^2/(4*τ)) := hmul
        _ = τ*a₀ + a₀*e^2/(4*τ) := by ring
        _ ≤ _ := add_le_add le_rfl hquad
    rw [hcurv, pow_add]
    calc
      _ = a₀*(1-x^d) + a₀*e := by dsimp [a₀,e]; ring
      _ ≤ a₀*(1-x^d) + (τ*a₀ + a₁*e^2/(4*τ)) := add_le_add le_rfl hcost
      _ = _ := by dsimp [a₀,a₁,e]; ring

/-- Positive mismatch between incoming and outgoing retention at the base
period. The reversed spectral orientation contributes zero. -/
private def forwardMismatch (d : ℕ) (a : ι × ι) : ℝ :=
  max (D.ρ a.1^d-D.ρ a.2^d) 0

omit [DecidableEq ι] in
private theorem forwardMismatch_nonneg (d : ℕ) (a : ι × ι) :
    0 ≤ forwardMismatch D d a := le_max_right _ _

private theorem forwardMismatch_le_one (d : ℕ) (a : ι × ι) :
    forwardMismatch D d a ≤ 1 :=
  max_le ((sub_le_self _ (D.pow_nonneg' _ _)).trans (D.pow_le_one' _ _)) zero_le_one

/-- Positive residual in the forward decrement after its incoming loss. -/
private def forwardMismatchMoment (p q d e : ℕ) : ℝ :=
  ∑' a, blockWeight D p q a * forwardMismatch D d a ^ e

private theorem forwardMismatchMoment_summable {p : ℕ} (hp : 2 ≤ p) (q d e : ℕ) :
    Summable (fun a => blockWeight D p q a * forwardMismatch D d a ^ e) :=
  (blockWeight_summable D hp q).of_nonneg_of_le
    (fun a => mul_nonneg (blockWeight_nonneg D p q a)
      (pow_nonneg (forwardMismatch_nonneg D d a) e))
    (fun a => mul_le_of_le_one_right (blockWeight_nonneg D p q a)
      (pow_le_one₀ (forwardMismatch_nonneg D d a) (forwardMismatch_le_one D d a)))

private theorem forwardMismatchMoment_nonneg (p q d e : ℕ) :
    0 ≤ forwardMismatchMoment D p q d e :=
  tsum_nonneg (fun a => mul_nonneg (blockWeight_nonneg D p q a)
    (pow_nonneg (forwardMismatch_nonneg D d a) e))

private theorem outgoing_le_incoming_add_mismatch {p : ℕ} (hp : 2 ≤ p) (q d : ℕ) :
    D.bss p q-D.bss p (q+d) ≤ incomingLoss D p q d + forwardMismatchMoment D p q d 1 := by
  have hA := blockWeight_summable D hp q
  have hB := blockWeight_summable D hp (q+d)
  have hI : Summable (fun a => blockWeight D p q a * (1-D.ρ a.1^d)) :=
    hA.of_nonneg_of_le (fun a =>
      mul_nonneg (blockWeight_nonneg D p q a) (sub_nonneg.mpr (D.pow_le_one' _ _)))
    (fun a => mul_le_of_le_one_right (blockWeight_nonneg D p q a)
      (sub_le_self _ (D.pow_nonneg' _ _)))
  rw [bss_eq_sum_pair D hp q, bss_eq_sum_pair D hp (q+d), ← hA.tsum_sub hB,
    incomingLoss_eq_sum_pair D hp, forwardMismatchMoment,
    ← hI.tsum_add (forwardMismatchMoment_summable D hp q d 1)]
  refine (hA.sub hB).tsum_le_tsum (fun a => ?_) (hI.add
    (forwardMismatchMoment_summable D hp q d 1))
  have hmul : blockWeight D p (q+d) a = blockWeight D p q a * D.ρ a.2^d := by
    unfold blockWeight
    split_ifs
    · ring
    · rw [pow_add]
      ring
  rw [hmul, pow_one]
  have h := mul_le_mul_of_nonneg_left (le_max_left (D.ρ a.1^d-D.ρ a.2^d) 0)
    (blockWeight_nonneg D p q a)
  change _ ≤ blockWeight D p q a * (1-D.ρ a.1^d) +
    blockWeight D p q a * max (D.ρ a.1^d-D.ρ a.2^d) 0
  linarith only [h]

private def forwardStrideCoeff (m d : ℕ) : ℝ := (d : ℝ) / ((m : ℝ)+1)

private theorem forwardMismatchMoment_le_earlier_of_smoothing {p : ℕ} (hp : 2 ≤ p)
    {q u n d e : ℕ} (hqu : u ≤ q) (hn : n*e ≤ q-u) (he : 0 < e)
    {K : ℝ} (hK : 0 ≤ K)
    (hsmooth : ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 → r^n*(1-r^d) ≤ K) :
    forwardMismatchMoment D p q d e ≤ K ^ e * D.bss (p+q-u) u := by
  have hpu : 2 ≤ p+q-u := by omega
  rw [bss_eq_sum_pair D hpu u, ← tsum_mul_left]
  apply (forwardMismatchMoment_summable D hp q d e).tsum_le_tsum _
    ((blockWeight_summable D hpu u).mul_left _)
  intro a
  unfold blockWeight
  by_cases hv : a.1 = D.i₀ ∨ a.2 = D.i₀
  · simp [hv]
  simp only [if_neg hv]
  let x := D.ρ a.1
  let y := D.ρ a.2
  let c := D.c a.1 a.2
  have hx := D.ρ_nonneg a.1
  have hy := D.ρ_nonneg a.2
  have hc := D.c_nonneg a.1 a.2
  have hg : 0 ≤ x^(p+q-u)*(y^u*c) :=
    mul_nonneg (pow_nonneg hx _) (mul_nonneg (pow_nonneg hy _) hc)
  change x^p*(y^q*c)*max (x^d-y^d) 0 ^ e ≤
    K ^ e * (x^(p+q-u)*(y^u*c))
  by_cases hxy : x ≤ y
  · rw [max_eq_right (sub_nonpos.mpr (pow_le_pow_left₀ hx hxy d)), zero_pow he.ne']
    rw [mul_zero]
    exact mul_nonneg (pow_nonneg hK _) hg
  have hx' : 0 < x := hy.trans_lt (lt_of_not_ge hxy)
  let r := y/x
  have h₀ : 0 ≤ r := div_nonneg hy hx
  have h₁ : r ≤ 1 := (div_le_one hx').2 (le_of_lt (lt_of_not_ge hxy))
  have hry : r*x = y := div_mul_cancel₀ _ hx'.ne'
  have hyq : y^q = y^u*(r^(q-u)*x^(q-u)) := by
    rw [← mul_pow, hry, ← pow_add, show u+(q-u) = q by omega]
  have hyd : y^d = r^d*x^d := by rw [← mul_pow, hry]
  have hb : 0 ≤ 1-r^d := sub_nonneg.mpr (pow_le_one₀ h₀ h₁)
  have hm : max (x^d-y^d) 0 = x^d*(1-r^d) := by
    rw [max_eq_left (sub_nonneg.mpr (pow_le_pow_left₀ hy (le_of_lt (lt_of_not_ge hxy)) d)), hyd]
    ring
  have hbnd := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h₀ h₁ hn)
    (pow_nonneg hb e)
  have hsm := hsmooth h₀ h₁
  have hr : r^(q-u)*(1-r^d)^e ≤ K ^ e := by
    calc
      _ ≤ r^(n*e)*(1-r^d)^e := hbnd
      _ = (r^n*(1-r^d))^e := by rw [pow_mul, mul_pow]
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (pow_nonneg h₀ _) hb) hsm _
  have hf : x^(p+q-u) = x^p*x^(q-u) := by
    rw [← pow_add, show p+q-u = p+(q-u) by omega]
  calc
    _ = (r^(q-u)*(1-r^d)^e)*(x^(p+q-u)*(y^u*c))*(x^d)^e := by
      conv_lhs => rw [hyq, hm]
      rw [hf, mul_pow]
      ring
    _ ≤ (r^(q-u)*(1-r^d)^e)*(x^(p+q-u)*(y^u*c)) :=
      mul_le_of_le_one_right
        (mul_nonneg (mul_nonneg (pow_nonneg h₀ _) (pow_nonneg hb _)) hg)
        (pow_le_one₀ (D.pow_nonneg' a.1 _) (D.pow_le_one' a.1 _))
    _ ≤ _ := mul_le_mul_of_nonneg_right hr hg

private theorem forwardMismatchMoment_le_cauchy {p : ℕ} (hp : 2 ≤ p) (q d : ℕ) :
    forwardMismatchMoment D p q d 1 ≤
      Real.sqrt (D.bss p q) * Real.sqrt (forwardMismatchMoment D p q d 2) := by
  let u (a : ι × ι) := Real.sqrt (blockWeight D p q a)
  let v (a : ι × ι) := u a * forwardMismatch D d a
  have hu (a : ι × ι) : u a ^ 2 = blockWeight D p q a :=
    Real.sq_sqrt (blockWeight_nonneg D p q a)
  have hv (a : ι × ι) : v a ^ 2 = blockWeight D p q a * forwardMismatch D d a ^ 2 := by
    rw [show v a = _ from rfl, mul_pow, hu]
  have h := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two (fun a => Real.sqrt_nonneg (blockWeight D p q a))
    (fun a => mul_nonneg (Real.sqrt_nonneg (blockWeight D p q a)) (forwardMismatch_nonneg D d a))
    (show Summable (fun a => u a ^ (2 : ℝ)) from by
      simpa only [show (2 : ℝ) = (2 : ℕ) by norm_num,
        Real.rpow_natCast, hu] using blockWeight_summable D hp q)
    (show Summable (fun a => v a ^ (2 : ℝ)) from by
      simpa only [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, hv] using
        forwardMismatchMoment_summable D hp q d 2)
  have hsU : (∑' a, u a ^ (2 : ℝ)) = D.bss p q := by
    rw [bss_eq_sum_pair D hp q]
    exact tsum_congr (fun a => (Real.rpow_natCast (u a) 2).trans (hu a))
  have hsV : (∑' a, v a ^ (2 : ℝ)) = forwardMismatchMoment D p q d 2 :=
    tsum_congr (fun a => (Real.rpow_natCast (v a) 2).trans (hv a))
  have hsUV : (∑' a, u a * v a) = forwardMismatchMoment D p q d 1 := by
    apply tsum_congr
    intro a
    rw [show v a = _ from rfl, pow_one, ← mul_assoc, ← pow_two, hu]
  have hc : (∑' a, u a*v a) ≤
      (∑' a, u a ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) * (∑' a, v a ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := h.2
  rwa [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, hsU, hsV, hsUV] at hc

end Spectral


section Wilson

open WilsonNativeSlabSignedContrast
open MathIR.YM.SU2PhysicalTransferEigenbasis

variable (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}
local notation "S" => NovSpatialTorus l
local notation "Z" => normPartition l hβ

/-- The second difference of the excited-to-excited block as the mark moves
inside one native cylinder. Its vacuum launch and arrival terms are removed. -/
def correctedNativeCurvature (F : ComplexSlabMark S w) (q d : ℕ) : ℝ :=
  complexThermalReference l hβ F q - 2*complexThermalReference l hβ F (q+d) +
    complexThermalReference l hβ F (q+2*d)

/-- This is a difference of the original periodic measurements, with both
vacuum contributions taken at the matching lags and common normalization. -/
theorem correctedNativeCurvature_eq_native (hl : 3 ≤ l.val) (F : ComplexSlabMark S w)
    {q d : ℕ} (hq : 1 ≤ q) (hf : 2*w+q+2*d+2 ≤ l.val) :
    let p := l.val-2*w-q
    correctedNativeCurvature l hβ F q d =
      (nativeReflectedComplexSlabPair l β F q (by omega) -
         2*nativeReflectedComplexSlabPair l β F (q+d) (by omega) +
         nativeReflectedComplexSlabPair l β F (q+2*d) (by omega)) -
      (complexVacuumLaunch l hβ F q - 2*complexVacuumLaunch l hβ F (q+d) +
         complexVacuumLaunch l hβ F (q+2*d)) -
      (complexVacuumArrival l hβ F p - 2*complexVacuumArrival l hβ F (p-d) +
         complexVacuumArrival l hβ F (p-2*d)) := by
  intro p
  have h₀ := nativeReflectedComplexSlabPair_sub_eq_blocks l hβ hl F
    (k := q) (s := d) hq (by omega)
  have h₁ := nativeReflectedComplexSlabPair_sub_eq_blocks l hβ hl F
    (k := q+d) (s := d) (by omega) (by omega)
  rw [show l.val-2*w-(q+d) = p-d by dsimp [p]; omega] at h₀ h₁
  simp only [show q+d+d = q+2*d by omega,
    show l.val-2*w-(q+2*d) = p-2*d by dsimp [p]; omega] at h₁
  unfold correctedNativeCurvature
  linarith only [h₀,h₁]

private theorem incomingLoss_div_le_nativeFourMark (hl : 3 ≤ l.val)
    (M : BoundedSlabMark S w) (hM : IsSlabGaugeInvariant S M)
    {q h : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h) (hf : 4*w+2*q+h+2 ≤ l.val) (d : ℕ) :
    incomingLoss (unitCapSpecData l hβ M hM) (l.val-2*w-q) q d / Z l.val ≤
      Real.sqrt (1 - Z (l.val+d) / Z l.val) *
        Real.sqrt (nativeFourMark l (β := β) M hM q h (by omega)) := by
  let D := unitCapSpecData l hβ M hM
  let n := l.val-4*w-2*q
  let p := l.val-2*w-q
  let z := Z l.val
  have hn : n + 4*w+2*q = l.val := by dsimp [n]; omega
  have hp : l.val+n = 2*p := by dsimp [n,p]; omega
  have hz : 0 < z := zero_lt_one.trans_le (one_le_normPartition_at l hβ (by omega))
  have h := incomingLoss_le_sqrt D (r := l.val) (n := n) (by omega)
    (by omega) hp q d
  change incomingLoss D p q d ≤
    Real.sqrt (z-Z (l.val+d)) * Real.sqrt (diagonalSquare D n q) at h
  have hscale :
      Real.sqrt (z-Z (l.val+d)) * Real.sqrt (diagonalSquare D n q) / z =
        Real.sqrt (1-Z (l.val+d)/z) * Real.sqrt (diagonalSquare D n q / z) := by
    rw [show 1 - Z (l.val+d)/z = (z-Z (l.val+d))/z by rw [sub_div, div_self hz.ne'],
        Real.sqrt_div' _ hz.le, Real.sqrt_div' _ hz.le, div_mul_div_comm,
        Real.mul_self_sqrt hz.le]
  refine ((div_le_div_of_nonneg_right h hz.le).trans_eq hscale).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (diagonalSquare_div_le_nativeFourMark l hβ hl M hM hq hh hf hn))
    (Real.sqrt_nonneg _)

private theorem complexOutgoingThermalDecrement_le_localTraceDrop_add_reference_curvature (hl : 3 ≤ l.val)
    (F : ComplexSlabMark S w) {q d h : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h)
    (hFour : 4*w+2*q+h+2 ≤ l.val) (hCurv : 2*w+q+2*d+2 ≤ l.val)
    {τ : ℝ} (hτ : 0 < τ) :
    complexOutgoingThermalDecrement l hβ F (l.val-2*w-q) q d ≤
      Real.sqrt (1-Z (l.val+d)/Z l.val) *
        (Real.sqrt (nativeFourMark l (β := β) F.rePart F.re_gaugeInvariant q h (by omega)) +
         Real.sqrt (nativeFourMark l (β := β) F.imPart F.im_gaugeInvariant q h (by omega))) +
      τ * complexThermalReference l hβ F q +
        correctedNativeCurvature l hβ F q d / (4*τ) := by
  let p := l.val-2*w-q
  let Re := unitCapSpecData l hβ F.rePart F.re_gaugeInvariant
  let Im := unitCapSpecData l hβ F.imPart F.im_gaugeInvariant
  let z := Z l.val
  have hp : 2*d+2 ≤ p := by dsimp [p]; omega
  have hz : 0 ≤ z := zero_le_one.trans (one_le_normPartition_at l hβ (by omega))
  have hRe := div_le_div_of_nonneg_right (outgoing_le_incoming_add_curvature Re hp q hτ) hz
  have hIm := div_le_div_of_nonneg_right (outgoing_le_incoming_add_curvature Im hp q hτ) hz
  have hR := incomingLoss_div_le_nativeFourMark l hβ hl F.rePart F.re_gaugeInvariant
    hq hh hFour d
  have hI := incomingLoss_div_le_nativeFourMark l hβ hl F.imPart F.im_gaugeInvariant
    hq hh hFour d
  have hcombine : (curvature Re p q d + curvature Im p q d)/z =
      correctedNativeCurvature l hβ F q d := by
    unfold curvature correctedNativeCurvature complexThermalReference
    change _ = (Re.bss p q + Im.bss p q)/z -
      2*((Re.bss (l.val-2*w-(q+d)) (q+d) + Im.bss (l.val-2*w-(q+d)) (q+d))/z) +
      (Re.bss (l.val-2*w-(q+2*d)) (q+2*d) + Im.bss (l.val-2*w-(q+2*d)) (q+2*d))/z
    rw [show l.val-2*w-(q+d) = p-d by dsimp [p]; omega,
        show l.val-2*w-(q+2*d) = p-2*d by dsimp [p]; omega]
    ring
  have hTherm : complexThermalReference l hβ F q = (Re.bss p q + Im.bss p q)/z := rfl
  rw [hTherm]
  rw [complexOutgoingThermalDecrement_eq_excited l hβ F (by omega : 2 ≤ p) q d]
  rw [← hcombine]
  simp only [add_div, mul_div_assoc, div_right_comm, mul_add] at hRe hIm ⊢
  linarith only [hRe, hIm, hR, hI]


/-- The corrected forward decrement is controlled by the actual local
bare temporal trace drop, the native four-mark envelopes, and a corrected
second difference on the same periodic Wilson geometry. -/
theorem complexOutgoingThermalDecrement_le_localTraceDrop_add_curvature (hl : 3 ≤ l.val)
    (F : ComplexSlabMark S w) {q d h : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h)
    (hFour : 4*w+2*q+h+2 ≤ l.val) (hCurv : 2*w+q+2*d+2 ≤ l.val)
    {τ : ℝ} (hτ : 0 < τ) :
    complexOutgoingThermalDecrement l hβ F (l.val-2*w-q) q d ≤
      Real.sqrt (1-Z (l.val+d)/Z l.val) *
        (Real.sqrt (nativeFourMark l (β := β) F.rePart F.re_gaugeInvariant q h (by omega)) +
         Real.sqrt (nativeFourMark l (β := β) F.imPart F.im_gaugeInvariant q h (by omega))) +
      τ * nativeReflectedComplexSlabPair l β F q (by omega) +
        correctedNativeCurvature l hβ F q d / (4*τ) := by
  refine (complexOutgoingThermalDecrement_le_localTraceDrop_add_reference_curvature l hβ
    hl F hq hh hFour hCurv hτ).trans ?_
  apply add_le_add (add_le_add le_rfl ?_) le_rfl
  exact mul_le_mul_of_nonneg_left
    (complexThermalReference_le_native l hβ hl F hq (by omega)) hτ.le

/-- The two existing four-mark returns pay both the trace-drop and
Young reference coefficients, with the original excited trace fraction
retained in the latter. -/
theorem complexOutgoingThermalDecrement_le_fourMark_curvature (hl : 3 ≤ l.val)
    (F : ComplexSlabMark S w) {q d h : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h)
    (hFour : 4*w+2*q+h+2 ≤ l.val) (hCurv : 2*w+q+2*d+2 ≤ l.val)
    {τ : ℝ} (hτ : 0 < τ) :
    complexOutgoingThermalDecrement l hβ F (l.val-2*w-q) q d ≤
      (Real.sqrt (1-Z (l.val+d)/Z l.val) + τ * Real.sqrt (1-(Z l.val)⁻¹)) *
        (Real.sqrt (nativeFourMark l (β := β) F.rePart F.re_gaugeInvariant q h (by omega)) +
         Real.sqrt (nativeFourMark l (β := β) F.imPart F.im_gaugeInvariant q h (by omega))) +
        correctedNativeCurvature l hβ F q d / (4*τ) := by
  refine (complexOutgoingThermalDecrement_le_localTraceDrop_add_reference_curvature l hβ
    hl F hq hh hFour hCurv hτ).trans ?_
  rw [add_mul, mul_assoc τ]
  apply add_le_add (add_le_add le_rfl ?_) le_rfl
  exact mul_le_mul_of_nonneg_left
    (complexThermalReference_le_nativeFourMark l hβ hl F hq hh hFour) hτ.le

/-- Earlier all-links log pressure is a directly measured replacement for
the bare trace factor in the same-cylinder mixed forward estimate. -/
theorem complexOutgoingThermalDecrement_le_logPressure_add_curvature (hl : 3 ≤ l.val)
    (F : ComplexSlabMark S w) (R : ℕ+) (hR : 2 ≤ R.val) (hRL : R.val < l.val)
    {q d h : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h)
    (hFour : 4*w+2*q+h+2 ≤ l.val) (hCurv : 2*w+q+2*d+2 ≤ l.val)
    {a η τ : ℝ} (hτ : 0 < τ)
    (hpressure : letI : NeZero R.val := ⟨R.ne_zero⟩
      letI : NeZero l.val := ⟨l.ne_zero⟩
      Real.log (WilsonTwoCylinderPressure.cylinderPartitionRatio l (β := β) R.val l.val) ≤
        η * (a * ((l.val : ℝ)-R.val))) :
    complexOutgoingThermalDecrement l hβ F (l.val-2*w-q) q d ≤
      Real.sqrt (η * ((d : ℝ)*a)) *
        (Real.sqrt (nativeFourMark l (β := β) F.rePart F.re_gaugeInvariant q h (by omega)) +
         Real.sqrt (nativeFourMark l (β := β) F.imPart F.im_gaugeInvariant q h (by omega))) +
      τ * nativeReflectedComplexSlabPair l β F q (by omega) +
        correctedNativeCurvature l hβ F q d / (4*τ) := by
  letI : NeZero R.val := ⟨R.ne_zero⟩
  letI : NeZero l.val := ⟨l.ne_zero⟩
  have hdrop := WilsonBareTemporalDecrement.normPartition_decrement_le_of_pressureDensity
    l hβ hR hRL d hpressure
  refine (complexOutgoingThermalDecrement_le_localTraceDrop_add_curvature l hβ hl
    F hq hh hFour hCurv hτ).trans ?_
  apply add_le_add (add_le_add ?_ le_rfl) le_rfl
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdrop)
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private theorem incomingLoss_div_le_quadraticFourMark (hl : 3 ≤ l.val)
    (M : BoundedSlabMark S w) (hM : IsSlabGaugeInvariant S M)
    {q h : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h) (hf : 4*w+2*q+h+2 ≤ l.val) (d : ℕ) :
    incomingLoss (unitCapSpecData l hβ M hM) (l.val-2*w-q) q d / Z l.val ≤
      Real.sqrt ((∑' i : physPosIdx S hβ,
        normEig l hβ i ^ l.val * (1 - normEig l hβ i ^ d)^2) / Z l.val) *
        Real.sqrt (nativeFourMark l (β := β) M hM q h (by omega)) := by
  let D := unitCapSpecData l hβ M hM
  let n := l.val-4*w-2*q
  let p := l.val-2*w-q
  let z := Z l.val
  have hn : n + 4*w+2*q = l.val := by dsimp [n]; omega
  have hp : l.val+n = 2*p := by dsimp [n,p]; omega
  have hz : 0 < z := zero_lt_one.trans_le (one_le_normPartition_at l hβ (by omega))
  let Q := ∑' i : physPosIdx S hβ, normEig l hβ i ^ l.val * (1 - normEig l hβ i ^ d)^2
  have h := incomingLoss_le_sqrt_quadratic D (r := l.val) (n := n) (by omega)
    (by omega) hp q d
  change incomingLoss D p q d ≤ Real.sqrt Q * Real.sqrt (diagonalSquare D n q) at h
  have hscale : Real.sqrt Q * Real.sqrt (diagonalSquare D n q) / z =
      Real.sqrt (Q/z) * Real.sqrt (diagonalSquare D n q / z) := by
    rw [Real.sqrt_div' _ hz.le, Real.sqrt_div' _ hz.le, div_mul_div_comm, Real.mul_self_sqrt hz.le]
  refine ((div_le_div_of_nonneg_right h hz.le).trans_eq hscale).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (diagonalSquare_div_le_nativeFourMark l hβ hl M hM hq hh hf hn))
    (Real.sqrt_nonneg _)

private def complexForwardMismatchMoment (F : ComplexSlabMark S w) (q d e : ℕ) : ℝ :=
  (forwardMismatchMoment (unitCapSpecData l hβ F.rePart F.re_gaugeInvariant)
    (l.val-2*w-q) q d e +
   forwardMismatchMoment (unitCapSpecData l hβ F.imPart F.im_gaugeInvariant)
    (l.val-2*w-q) q d e) / Z l.val

/-- The on-period excited quadratic residual after the incoming loss.
Only the positive mismatch between incoming and outgoing retention enters. -/
def oneSidedCorrectedNativeCurvature (F : ComplexSlabMark S w) (q d : ℕ) : ℝ :=
  complexForwardMismatchMoment l hβ F q d 2

private theorem sqrt_mul_add_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt a*Real.sqrt c + Real.sqrt b*Real.sqrt d ≤
      Real.sqrt (a+b)*Real.sqrt (c+d) := by
  let f (v : Bool) := if v then a else b
  let g (v : Bool) := if v then c else d
  have h := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset Bool)
    (f := f) (g := g) (fun v => by cases v <;> assumption)
    (fun v => by cases v <;> assumption)
  simpa [f, g, Fintype.sum_bool, add_comm] using h

private theorem complexForwardMismatchMoment_le_cauchy (hl : 3 ≤ l.val)
    (F : ComplexSlabMark S w) {q d : ℕ} (hfit : 2*w+q+2 ≤ l.val) :
    complexForwardMismatchMoment l hβ F q d 1 ≤
      Real.sqrt (complexThermalReference l hβ F q) *
        Real.sqrt (oneSidedCorrectedNativeCurvature l hβ F q d) := by
  let p := l.val-2*w-q
  let Re := unitCapSpecData l hβ F.rePart F.re_gaugeInvariant
  let Im := unitCapSpecData l hβ F.imPart F.im_gaugeInvariant
  have hp : 2 ≤ p := by dsimp [p]; omega
  have hz : 0 ≤ Z l.val := zero_le_one.trans (one_le_normPartition_at l hβ (by omega))
  have h := add_le_add (forwardMismatchMoment_le_cauchy Re hp q d)
    (forwardMismatchMoment_le_cauchy Im hp q d)
  have hcs := sqrt_mul_add_le (a := Re.bss p q) (b := Im.bss p q)
    (c := forwardMismatchMoment Re p q d 2) (d := forwardMismatchMoment Im p q d 2)
    (by rw [bss_eq_sum_pair Re hp]; exact tsum_nonneg (blockWeight_nonneg Re _ _))
    (by rw [bss_eq_sum_pair Im hp]; exact tsum_nonneg (blockWeight_nonneg Im _ _))
    (forwardMismatchMoment_nonneg Re _ _ _ _) (forwardMismatchMoment_nonneg Im _ _ _ _)
  refine (div_le_div_of_nonneg_right (h.trans hcs) hz).trans_eq ?_
  unfold oneSidedCorrectedNativeCurvature complexForwardMismatchMoment complexThermalReference
  rw [Real.sqrt_div' _ hz, Real.sqrt_div' _ hz, div_mul_div_comm, Real.mul_self_sqrt hz]

private theorem complexForwardMismatchMoment_le_earlierThermal_of_smoothing (hl : 3 ≤ l.val)
    (F : ComplexSlabMark S w) {q u n d e : ℕ} (hqu : u ≤ q)
    (hfit : 2*w+q+2 ≤ l.val) (hn : n*e ≤ q-u) (he : 0 < e)
    {K : ℝ} (hK : 0 ≤ K)
    (hsmooth : ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 → r^n*(1-r^d) ≤ K) :
    complexForwardMismatchMoment l hβ F q d e ≤ K ^ e *
      complexThermalReference l hβ F u := by
  let p := l.val-2*w-q
  let Re := unitCapSpecData l hβ F.rePart F.re_gaugeInvariant
  let Im := unitCapSpecData l hβ F.imPart F.im_gaugeInvariant
  have hp : 2 ≤ p := by dsimp [p]; omega
  have hz : 0 ≤ Z l.val := zero_le_one.trans (one_le_normPartition_at l hβ (by omega))
  have h := div_le_div_of_nonneg_right (add_le_add
    (forwardMismatchMoment_le_earlier_of_smoothing Re hp hqu hn he hK hsmooth)
    (forwardMismatchMoment_le_earlier_of_smoothing Im hp hqu hn he hK hsmooth)) hz
  have hpq : p+q-u = l.val-2*w-u := by dsimp [p]; omega
  rw [← mul_add, mul_div_assoc, hpq] at h
  exact h

private theorem complexForwardMismatchMoment_le_earlierThermal (hl : 3 ≤ l.val)
    (F : ComplexSlabMark S w) {q u n d e : ℕ} (hqu : u ≤ q)
    (hfit : 2*w+q+2 ≤ l.val) (hn : n*e ≤ q-u) (he : 0 < e) :
    complexForwardMismatchMoment l hβ F q d e ≤ forwardStrideCoeff n d ^ e *
      complexThermalReference l hβ F u :=
  complexForwardMismatchMoment_le_earlierThermal_of_smoothing l hβ hl F hqu hfit hn he
    (by unfold forwardStrideCoeff; positivity)
    (fun h₀ h₁ => MathIR.YM.SU2HighIncomingPlaquetteEndpoint.ratio_smoothing h₀ h₁ n d)

private theorem complexForwardMismatchMoment_le_native (hl : 3 ≤ l.val)
    (F : ComplexSlabMark S w) {q u n d e : ℕ} (hu : 1 ≤ u) (hqu : u ≤ q)
    (hfit : 2*w+q+2 ≤ l.val) (hn : n*e ≤ q-u) (he : 0 < e) :
    complexForwardMismatchMoment l hβ F q d e ≤ forwardStrideCoeff n d ^ e *
      nativeReflectedComplexSlabPair l β F u (by omega) := by
  refine (complexForwardMismatchMoment_le_earlierThermal l hβ hl F hqu hfit hn he).trans ?_
  apply mul_le_mul_of_nonneg_left (complexThermalReference_le_native l hβ hl F hu (by omega))
  unfold forwardStrideCoeff
  positivity

/-- A single earlier return of the original mark bounds the one-sided
curvature, with no fit restriction on a translated second-difference stencil. -/
theorem oneSidedCorrectedNativeCurvature_le_earlierNative (hl : 3 ≤ l.val)
    (F : ComplexSlabMark S w) {q u d : ℕ} (hu : 1 ≤ u) (hqu : u ≤ q)
    (hfit : 2*w+q+2 ≤ l.val) :
    oneSidedCorrectedNativeCurvature l hβ F q d ≤
      ((d : ℝ) / ((((q-u)/2 : ℕ) : ℝ)+1))^2 * nativeReflectedComplexSlabPair l β F u (by omega) :=
  complexForwardMismatchMoment_le_native l hβ hl F hu hqu hfit (by omega) (by omega)

private theorem complexOutgoingThermalDecrement_le_quadraticTrace_add_mismatch (hl : 3 ≤ l.val)
    (F : ComplexSlabMark S w) {q d h : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h)
    (hFour : 4*w+2*q+h+2 ≤ l.val) :
    complexOutgoingThermalDecrement l hβ F (l.val-2*w-q) q d ≤
      Real.sqrt ((∑' i : physPosIdx S hβ,
        normEig l hβ i ^ l.val * (1 - normEig l hβ i ^ d)^2) / Z l.val) *
        (Real.sqrt (nativeFourMark l (β := β) F.rePart F.re_gaugeInvariant q h (by omega)) +
         Real.sqrt (nativeFourMark l (β := β) F.imPart F.im_gaugeInvariant q h (by omega))) +
      complexForwardMismatchMoment l hβ F q d 1 := by
  let p := l.val-2*w-q
  let Re := unitCapSpecData l hβ F.rePart F.re_gaugeInvariant
  let Im := unitCapSpecData l hβ F.imPart F.im_gaugeInvariant
  have hp : 2 ≤ p := by dsimp [p]; omega
  have hz : 0 ≤ Z l.val := zero_le_one.trans (one_le_normPartition_at l hβ (by omega))
  have h := div_le_div_of_nonneg_right (add_le_add
    (outgoing_le_incoming_add_mismatch Re hp q d) (outgoing_le_incoming_add_mismatch Im hp q d)) hz
  have hRe := incomingLoss_div_le_quadraticFourMark l hβ hl F.rePart F.re_gaugeInvariant
    hq hh hFour d
  have hIm := incomingLoss_div_le_quadraticFourMark l hβ hl F.imPart F.im_gaugeInvariant
    hq hh hFour d
  rw [complexOutgoingThermalDecrement_eq_excited l hβ F hp q d]
  unfold complexForwardMismatchMoment
  simp only [add_div, mul_add] at h ⊢
  linarith only [h, hRe, hIm]

/-- The corrected forward decrement is bounded using the quadratic bare
retention loss, the base excited reference, and one earlier same-period
native return of the forward mark. -/
theorem complexOutgoingThermalDecrement_le_quadraticTrace_add_oneSidedAnchor (hl : 3 ≤ l.val)
    (F : ComplexSlabMark S w) {q u d h : ℕ} (hu : 1 ≤ u) (hqu : u ≤ q) (hh : 1 ≤ h)
    (hFour : 4*w+2*q+h+2 ≤ l.val) :
    complexOutgoingThermalDecrement l hβ F (l.val-2*w-q) q d ≤
      Real.sqrt (WilsonBareTemporalDecrement.normPartitionQuadraticDrop l hβ l.val d) *
        (Real.sqrt (nativeFourMark l (β := β) F.rePart F.re_gaugeInvariant q h (by omega)) +
         Real.sqrt (nativeFourMark l (β := β) F.imPart F.im_gaugeInvariant q h (by omega))) +
      ((d : ℝ) / ((((q-u)/2 : ℕ) : ℝ)+1)) *
        (Real.sqrt (complexThermalReference l hβ F q) *
          Real.sqrt (nativeReflectedComplexSlabPair l β F u (by omega))) := by
  refine (complexOutgoingThermalDecrement_le_quadraticTrace_add_mismatch l hβ
    hl F (by omega) hh hFour).trans (add_le_add le_rfl ?_)
  have hfit : 2*w+q+2 ≤ l.val := by omega
  refine (complexForwardMismatchMoment_le_cauchy l hβ hl F hfit).trans ?_
  let K : ℝ := (d : ℝ) / ((((q-u)/2 : ℕ) : ℝ)+1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have h := Real.sqrt_le_sqrt (oneSidedCorrectedNativeCurvature_le_earlierNative l hβ
    hl F (d := d) hu hqu hfit)
  change _ ≤ Real.sqrt (K^2 * _) at h
  rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK] at h
  convert mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (complexThermalReference l hβ F q))
    using 1
  ring

/-- A direct bound with one earlier return alone, using all available
ratio powers in one application of retention smoothing. -/
theorem complexOutgoingThermalDecrement_le_quadraticTrace_add_earlierNative (hl : 3 ≤ l.val)
    (F : ComplexSlabMark S w) {q u d h : ℕ} (hu : 1 ≤ u) (hqu : u ≤ q) (hh : 1 ≤ h)
    (hFour : 4*w+2*q+h+2 ≤ l.val) :
    complexOutgoingThermalDecrement l hβ F (l.val-2*w-q) q d ≤
      Real.sqrt (WilsonBareTemporalDecrement.normPartitionQuadraticDrop l hβ l.val d) *
        (Real.sqrt (nativeFourMark l (β := β) F.rePart F.re_gaugeInvariant q h (by omega)) +
         Real.sqrt (nativeFourMark l (β := β) F.imPart F.im_gaugeInvariant q h (by omega))) +
      ((d : ℝ) / (((q-u : ℕ) : ℝ)+1)) * nativeReflectedComplexSlabPair l β F u (by omega) := by
  refine (complexOutgoingThermalDecrement_le_quadraticTrace_add_mismatch l hβ
    hl F (by omega) hh hFour).trans (add_le_add le_rfl ?_)
  simpa only [forwardStrideCoeff, pow_one] using
    complexForwardMismatchMoment_le_native l hβ hl F (n := q-u) (d := d) hu hqu
      (by omega) (e := 1) (by omega) (by omega)

/-- The linear earlier-anchor coefficient can use only the excited
block at the anchor, removing all vacuum terms before the comparison. -/
theorem complexOutgoingThermalDecrement_le_quadraticTrace_add_earlierThermal (hl : 3 ≤ l.val)
    (F : ComplexSlabMark S w) {q u d h : ℕ} (hq : 1 ≤ q) (hqu : u ≤ q) (hh : 1 ≤ h)
    (hFour : 4*w+2*q+h+2 ≤ l.val) :
    complexOutgoingThermalDecrement l hβ F (l.val-2*w-q) q d ≤
      Real.sqrt (WilsonBareTemporalDecrement.normPartitionQuadraticDrop l hβ l.val d) *
        (Real.sqrt (nativeFourMark l (β := β) F.rePart F.re_gaugeInvariant q h (by omega)) +
         Real.sqrt (nativeFourMark l (β := β) F.imPart F.im_gaugeInvariant q h (by omega))) +
      ((d : ℝ) / (((q-u : ℕ) : ℝ)+1)) * complexThermalReference l hβ F u := by
  refine (complexOutgoingThermalDecrement_le_quadraticTrace_add_mismatch l hβ
    hl F hq hh hFour).trans (add_le_add le_rfl ?_)
  simpa only [forwardStrideCoeff, pow_one] using
    complexForwardMismatchMoment_le_earlierThermal l hβ hl F (n := q-u) (d := d) hqu
      (by omega) (e := 1) (by omega) (by omega)

/-- A positive earlier buffer reduces the cost of the excited block to
the exponential smoothing coefficient on the original Wilson cylinder. -/
theorem complexOutgoingThermalDecrement_le_quadraticTrace_add_earlierThermal_exp (hl : 3 ≤ l.val)
    (F : ComplexSlabMark S w) {q u d h : ℕ} (hq : 1 ≤ q) (huq : u < q) (hh : 1 ≤ h)
    (hFour : 4*w+2*q+h+2 ≤ l.val) :
    complexOutgoingThermalDecrement l hβ F (l.val-2*w-q) q d ≤
      Real.sqrt (WilsonBareTemporalDecrement.normPartitionQuadraticDrop l hβ l.val d) *
        (Real.sqrt (nativeFourMark l (β := β) F.rePart F.re_gaugeInvariant q h (by omega)) +
         Real.sqrt (nativeFourMark l (β := β) F.imPart F.im_gaugeInvariant q h (by omega))) +
      ((d : ℝ) / (Real.exp 1 * ((q-u : ℕ) : ℝ))) * complexThermalReference l hβ F u := by
  refine (complexOutgoingThermalDecrement_le_quadraticTrace_add_mismatch l hβ
    hl F hq hh hFour).trans (add_le_add le_rfl ?_)
  simpa only [pow_one] using
    complexForwardMismatchMoment_le_earlierThermal_of_smoothing l hβ hl F
      (n := q-u) (d := d) huq.le (by omega) (e := 1) (by omega) (by omega)
      (by positivity : 0 ≤ (d : ℝ) / (Real.exp 1 * ((q-u : ℕ) : ℝ)))
      (fun h₀ h₁ => MathIR.YM.SU2HighIncomingPlaquetteEndpoint.ratio_smoothing_le_exp
        h₀ h₁ (Nat.sub_pos_of_lt huq) d)

end Wilson

#print axioms oneSidedCorrectedNativeCurvature_le_earlierNative
#print axioms complexOutgoingThermalDecrement_le_quadraticTrace_add_oneSidedAnchor
#print axioms complexOutgoingThermalDecrement_le_quadraticTrace_add_earlierNative
#print axioms complexOutgoingThermalDecrement_le_quadraticTrace_add_earlierThermal
#print axioms complexOutgoingThermalDecrement_le_quadraticTrace_add_earlierThermal_exp
#print axioms correctedNativeCurvature_eq_native
#print axioms complexOutgoingThermalDecrement_le_localTraceDrop_add_curvature
#print axioms complexOutgoingThermalDecrement_le_logPressure_add_curvature
#print axioms complexOutgoingThermalDecrement_le_fourMark_curvature

end NovemberBridge.WilsonForwardDecrementCurvature
