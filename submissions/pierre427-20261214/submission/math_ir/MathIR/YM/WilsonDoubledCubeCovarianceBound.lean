import MathIR.YM.WilsonCubeCovarianceShells
import Mathlib.Probability.Moments.SubGaussian

/-! # Bounds for the signed covariance sum on doubled Wilson cubes
Normalized pressure is monotone in the side length, so a dyadic cancellation
estimate controls intermediate sides. A product-Haar base estimate supplies
a nonzero interval of bare couplings uniformly over all sides.
verification_level: 2. formal_target: the integrated signed sum on actual
periodic four-tori. what_it_does_not_establish: the matched weak-coupling seed. -/

open MeasureTheory ProbabilityTheory
open MathIR.YM.SU2WilsonBoxPurity MathIR.YM.WilsonCubeCovarianceShells
open MathIR.YM.WilsonCubeDefectResponse MathIR.YM.SU2PeriodicTorus4D
open MathIR.YM.SU2WilsonFreeEnergy MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq

namespace MathIR.YM.WilsonDoubledCubeCovarianceBound
noncomputable section

private theorem deficit_density {L : ℕ} (hL : 2 ≤ L) (β : ℝ) :
    cubeDeficit L β = 16*(L:ℝ)^4*(cubePressureDensity L β-cubePressureDensity (2*L) β) := by
  have hp : (L:ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  unfold cubeDeficit cubePressureDensity
  change 16*Real.log (partition (cube L) β)-Real.log (partition (cube (2*L)) β) = _
  push_cast
  field_simp
  ring

/-- At any nonnegative bare coupling, the unnormalized deficit at an arbitrary
intermediate side is bounded by two neighboring dyadic deficits. -/
theorem intermediate_deficit {T l : ℕ} (hT : 2 ≤ T) (h₁ : T ≤ l) (h₂ : l ≤ 2*T)
    {β : ℝ} (hβ : 0 ≤ β) :
    cubeDeficit l β ≤ 16*cubeDeficit T β + cubeDeficit (2*T) β := by
  let p (n : ℕ) := cubePressureDensity n β
  have ht : 2 ≤ 2*T := by omega
  have hsmall : p l ≤ p T := cubePressureDensity_antitone hT h₁ hβ
  have hlarge : p (2*(2*T)) ≤ p (2*l) :=
    cubePressureDensity_antitone (by omega) (by omega) hβ
  have hpos : 0 ≤ p T - p (2*(2*T)) :=
    sub_nonneg.mpr (cubePressureDensity_antitone hT (by omega) hβ)
  have hvol : (l:ℝ)^4 ≤ (2*(T:ℝ))^4 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast h₂) _
  rw [deficit_density (hT.trans h₁), deficit_density hT, deficit_density ht]
  change 16*(l:ℝ)^4*(p l-p (2*l)) ≤
    16*(16*(T:ℝ)^4*(p T-p (2*T))) + 16*((2*T:ℕ):ℝ)^4*(p (2*T)-p (2*(2*T)))
  push_cast
  calc
    _ ≤ 16*(l:ℝ)^4*(p T-p (2*(2*T))) :=
      mul_le_mul_of_nonneg_left (sub_le_sub hsmall hlarge) (by positivity)
    _ ≤ 16*(2*(T:ℝ))^4*(p T-p (2*(2*T))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvol (by norm_num)) hpos
    _ = _ := by ring

private theorem simple (L : ℕ) (hL : 2 ≤ L) (p : Face L hL) :
    ∃ e, PhysPlaqContainsOnce (box L hL) e p := by
  let Λ := box L hL
  have hinj : Function.Injective (Λ.plaqEdges p) :=
    (torusEdgeEquiv L L L L).injective.comp
      (MathIR.YM.SU2PeriodicTorus4DFreeEnergyAndConditionalGap.torusPlaqEdge_injective hL hL hL hL _)
  exact ⟨Λ.plaqEdges p 0, Or.inl ⟨rfl,hinj.ne (by decide),hinj.ne (by decide),hinj.ne (by decide)⟩⟩

private theorem partition_eq (L : ℕ) (hL : 2 ≤ L) (β : ℝ) :
    partition (cube L) β = wilsonZ β (box L hL) (μ L hL) := by
  unfold partition
  rw [dif_pos (show ∀ i, 2 ≤ cube L i from fun _ => hL)]
  rfl

/-- An explicit base estimate uses the centered, bounded action in Haar
measure on the small box and Jensen's lower bound on the doubled box. -/
theorem side_two_deficit {β : ℝ} (hβ : 0 ≤ β) : cubeDeficit 2 β ≤ 73728*β^2 := by
  let Λ := box 2 (by decide)
  let ν := μ 2 (by decide)
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_prodHaarMeasure _ _
  have hzero : ∫ U, totalPlaq Λ U ∂ν = 0 :=
    integral_totalPlaq_canonicalHaar_eq_zero Λ (simple 2 (by decide))
  have habs (U) : |totalPlaq Λ U| ≤ 96 := abs_totalPlaq_le Λ U
  have hsmall : Real.log (wilsonZ β Λ ν) ≤ 4608*β^2 := by
    rcases hβ.eq_or_lt with h|h
    · subst β; simp [wilsonZ_zero]
    have H := ProbabilityTheory.mgf_le_of_mem_Icc_of_integral_eq_zero
      (X := totalPlaq Λ) (μ := ν) (a := -96) (b := 96)
      (continuous_totalPlaq Λ).aemeasurable (ae_of_all ν fun U => abs_le.mp (habs U)) hzero h
    change wilsonZ β Λ ν ≤ _ at H
    have HH := Real.log_le_log (wilsonZ_pos β Λ ν) H
    rw [Real.log_exp] at HH
    norm_num [Real.norm_eq_abs] at HH
    linarith
  have hlarge := wilson_logZ_ge_zero_canonical hβ (box 4 (by decide)) (simple 4 (by decide))
  change 16*Real.log (partition (cube 2) β) - Real.log (partition (cube 4) β) ≤ _
  rw [partition_eq 2 (by decide), partition_eq 4 (by decide)]
  change Real.log (wilsonZ β (box 2 (by decide)) (μ 2 (by decide))) ≤ _ at hsmall
  linarith

/-- A small starting deficit decays at least as a power with exponent equal
to the length dilation along its dyadic sequence. -/
theorem dyadic_deficit_decay {L : ℕ} (hL : 2 ≤ L) {β z : ℝ} (hβ : 0 ≤ β)
    (hz0 : 0 ≤ z) (hz : z ≤ 1/2) (hbase : 15000*cubeDeficit L β ≤ z) (j : ℕ) :
    15000*cubeDeficit (2^j*L) β ≤ z^(2^j : ℕ) := by
  induction j with
  | zero => simpa using hbase
  | succ j ih =>
    let T := 2^j*L
    have hT : 2 ≤ T := hL.trans (Nat.le_mul_of_pos_left L (by positivity))
    have hpow : z^(2^j : ℕ) ≤ 1/2 :=
      (pow_le_pow_of_le_one hz0 (by linarith : z ≤ 1)
        (Nat.one_le_pow j 2 (by decide))).trans (by simpa using hz)
    have hseed : cubeDeficit T β ≤ 1/30000 := by
      change 15000*cubeDeficit T β ≤ _ at ih
      linarith
    have hd := (cubeDeficit_doubling hT hβ hseed).2
    change 15000*cubeDeficit T β ≤ _ at ih
    have hs := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 15000)
      (cubeDeficit_nonneg hT hβ)) ih 2
    rw [pow_succ', Nat.mul_assoc]
    change 15000*cubeDeficit (2*T) β ≤ _
    rw [show 2*2^j = 2^j*2 by omega, pow_mul]
    nlinarith only [hd,hs]

/-- For every box size, with no assumed seed, all signed covariance classes
together meet the seed threshold on this fixed strong-coupling interval. -/
theorem signed_covariance_all_sides {L : ℕ} (hL : 2 ≤ L) {β : ℝ}
    (hβ : 0 ≤ β) (hsmall : β ≤ 1/200000) :
    0 ≤ (∑ c ∈ commonClasses L hL, integratedClass L hL β c) ∧
    (∑ c ∈ commonClasses L hL, integratedClass L hL β c) ≤ 1/30000 := by
  rw [← cube_eq_classes]
  refine ⟨cubeDeficit_nonneg hL hβ,?_⟩
  have hsq := pow_le_pow_left₀ hβ hsmall 2
  have hb := side_two_deficit hβ
  have base : 15000*cubeDeficit 2 β ≤ 1/34 := by nlinarith only [hsq,hb]
  obtain ⟨j,h₁,h₂⟩ := dyadic_bracket (L := 2) (by decide) hL
  have H (k : ℕ) : 15000*cubeDeficit (2^k*2) β ≤ 1/34 := by
    refine (dyadic_deficit_decay (by decide : 2 ≤ 2) hβ (by norm_num : (0:ℝ) ≤ 1/34)
      (by norm_num) base k).trans ?_
    simpa only [pow_one] using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/34)
      (by norm_num : (1/34:ℝ) ≤ 1) (Nat.one_le_pow k 2 (by decide))
  have ht : 2 ≤ 2^j*2 := Nat.le_mul_of_pos_left 2 (by positivity)
  have hi := intermediate_deficit ht h₁ h₂ hβ
  have hd := H (j+1)
  rw [pow_succ',Nat.mul_assoc] at hd
  linarith only [hi,H j,hd]

/-- A finite polynomial moment of the same Haar action used in the Wilson law. -/
def haarBinomial (L : ℕ) (h : 2 ≤ L) (β : ℝ) (n : ℕ) : ℝ :=
  ∫ U, (1 + β * totalPlaq (box L h) U / n)^n ∂(μ L h)

/-- Uniform additive log-partition error for the degree-`n` moment. -/
def momentError (L : ℕ) (h : 2 ≤ L) (β : ℝ) (n : ℕ) : ℝ :=
  2 * (β * (box L h).P)^2 / n

private theorem binomial_sandwich {x R : ℝ} {n : ℕ} (hn : 0 < n) (hx : |x| ≤ R)
    (hR : 2*R ≤ n) :
    Real.exp (x - 2*R^2/n) ≤ (1+x/n)^n ∧ (1+x/n)^n ≤ Real.exp x := by
  let t := x/(n:ℝ)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hxt : t*(n:ℝ) = x := div_mul_cancel₀ _ hn'.ne'
  have ht : -(1/2:ℝ) ≤ t := by
    apply (le_div_iff₀ hn').2
    linarith [(abs_le.mp hx).1]
  have hp : 0 < 1+t := by linarith
  have hlow : t - 2*t^2 ≤ 1 - (1+t)⁻¹ := by
    rw [le_sub_iff_add_le', ← le_sub_iff_add_le, inv_eq_one_div, div_le_iff₀ hp]
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1+2*t by linarith)]
  have hlog := hlow.trans (Real.one_sub_inv_le_log_of_pos hp)
  have hsq : x^2 ≤ R^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have he : (n:ℝ)*t^2 ≤ R^2/n := by
    apply (le_div_iff₀ hn').2
    calc
      _ = (t*(n:ℝ))^2 := by ring
      _ ≤ _ := hxt ▸ hsq
  change _ ≤ (1+t)^n ∧ (1+t)^n ≤ _
  rw [← Real.exp_log (pow_pos hp n), Real.log_pow]
  constructor
  · apply Real.exp_le_exp.mpr
    rw [show 2*R^2/(n:ℝ) = 2*(R^2/n) by ring]
    nlinarith only [he,hxt,mul_le_mul_of_nonneg_left hlog hn'.le]
  · apply Real.exp_le_exp.mpr
    nlinarith only [hxt,mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos hp) hn'.le]

theorem log_partition_moment {L : ℕ} (h : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β)
    {n : ℕ} (hn : 0 < n) (hdegree : 2*(β*(box L h).P) ≤ n) :
    Real.log (haarBinomial L h β n) ≤ Real.log (partition (cube L) β) ∧
    Real.log (partition (cube L) β) ≤ Real.log (haarBinomial L h β n) + momentError L h β n := by
  let Λ := box L h
  let ν := μ L h
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_prodHaarMeasure _ _
  let e := momentError L h β n
  let f := fun U => (1 + β*totalPlaq Λ U/n)^n
  have hf : Continuous f :=
    (continuous_const.add ((continuous_const.mul (continuous_totalPlaq Λ)).div_const _)).pow n
  have hi := hf.integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)
  have hw := integrable_wilsonBoltzmann β Λ ν
  have bounds (U) : Real.exp (-e)*wilsonBoltzmann β Λ U ≤ f U ∧ f U ≤ wilsonBoltzmann β Λ U := by
    have h := binomial_sandwich hn (R := β*Λ.P) (x := β*totalPlaq Λ U)
      (by rw [abs_mul, abs_of_nonneg hβ]; exact mul_le_mul_of_nonneg_left (abs_totalPlaq_le Λ U) hβ) hdegree
    change Real.exp (-e)*Real.exp (β*totalPlaq Λ U) ≤ f U ∧ _
    rw [← Real.exp_add]
    rw [add_comm (-e), ← sub_eq_add_neg]
    exact h
  have hl := integral_mono (hw.const_mul (Real.exp (-e))) hi (fun U => (bounds U).1)
  rw [integral_const_mul] at hl
  change Real.exp (-e)*wilsonZ β Λ ν ≤ haarBinomial L h β n at hl
  have hp := mul_pos (Real.exp_pos (-e)) (wilsonZ_pos β Λ ν)
  rw [partition_eq L h]
  refine ⟨Real.log_le_log (hp.trans_le hl) (integral_mono hi hw fun U => (bounds U).2), ?_⟩
  have HH := Real.log_le_log hp hl
  rw [Real.log_mul (Real.exp_pos _).ne' (wilsonZ_pos β Λ ν).ne', Real.log_exp] at HH
  change _ ≤ _ + e
  linarith

/-- At any nonnegative coupling the signed sum is bounded above using just
two polynomial Haar integrals. The degree on each side can be chosen independently. -/
theorem signed_covariance_moment_upper {L : ℕ} (h : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hs : 2*(β*(box L h).P) ≤ n)
    (hb : 2*(β*(box (2*L) (by omega)).P) ≤ m) :
    (∑ c ∈ commonClasses L h, integratedClass L h β c) ≤
      16*(Real.log (haarBinomial L h β n) + momentError L h β n) -
      Real.log (haarBinomial (2*L) (by omega) β m) := by
  rw [← cube_eq_classes]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (log_partition_moment h hβ hn hs).2
    (by norm_num)) (log_partition_moment (by omega) hβ hm hb).1

/-- The reverse enclosure lets finite moments also exclude a candidate seed. -/
theorem signed_covariance_moment_lower {L : ℕ} (h : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hs : 2*(β*(box L h).P) ≤ n)
    (hb : 2*(β*(box (2*L) (by omega)).P) ≤ m) :
    16*Real.log (haarBinomial L h β n) -
      (Real.log (haarBinomial (2*L) (by omega) β m) + momentError (2*L) (by omega) β m) ≤
      ∑ c ∈ commonClasses L h, integratedClass L h β c := by
  rw [← cube_eq_classes]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (log_partition_moment h hβ hn hs).1
    (by norm_num)) (log_partition_moment (by omega) hβ hm hb).2

#print axioms signed_covariance_moment_lower
#print axioms signed_covariance_moment_upper
#print axioms signed_covariance_all_sides
end
end MathIR.YM.WilsonDoubledCubeCovarianceBound
