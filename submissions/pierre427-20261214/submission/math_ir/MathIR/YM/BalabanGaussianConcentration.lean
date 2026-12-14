import MathIR.YM.BalabanStage2FreeGaussianRG
import MathIR.Vendor.SLT.GaussianLipConcen
import MathIR.Vendor.SLT.HansonWright

/-!
# Concentration for the existing free soft-block law

The standard normal in SLT is identified with Mathlib's standard normal, so
the estimates apply under the exact pushforward law of the existing free RG
step. The quadratic statistic is pulled back through the covariance square
root before its two matrix norms are computed.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix MatrixOrder NNReal

namespace MathIR.YM.BalabanGaussianConcentration

open BalabanStage2FreeGaussianRG

private theorem stdGaussianE_eq (n : ℕ) :
    GaussianMeasure.stdGaussianE n = stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  exact map_pi_eq_stdGaussian

private theorem centeredGaussian_map_sqrt {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    multivariateGaussian 0 S =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).map (matCLM (CFC.sqrt S)) := by
  simp only [multivariateGaussian, zero_add]
  rfl

/-- Two-sided concentration for a shifted Gaussian with arbitrary
finite coordinate labels. The covariance factor may be degenerate. -/
theorem affine_gaussian_lipschitz_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hn : 0 < Fintype.card ι) (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    {f : EuclideanSpace ℝ ι → ℝ} {L K : ℝ≥0}
    (hf : LipschitzWith L f) (hK : 0 < K)
    (hcap : L * ‖matCLM (CFC.sqrt S)‖₊ ≤ K) {t : ℝ} (ht : 0 < t) :
    let μ := multivariateGaussian m S
    (μ {x | t ≤ |f x - ∫ y, f y ∂μ|}).toReal ≤
      2 * Real.exp (-t ^ 2 / (2 * (K : ℝ) ^ 2)) := by
  let n := Fintype.card ι
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).equiv (EuclideanSpace.basisFun ι ℝ)
    (Fintype.equivFin ι).symm
  let B := matCLM (CFC.sqrt S)
  let A := fun x => m + B x
  let F := A ∘ e
  have hA : LipschitzWith ‖B‖₊ A := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    change dist (m + B x) (m + B y) ≤ _
    rw [dist_add_left]
    exact B.lipschitz.dist_le_mul x y
  have hF : LipschitzWith ‖B‖₊ F := by simpa using hA.comp e.lipschitz
  have hmap : multivariateGaussian m S = (stdGaussian (EuclideanSpace ℝ (Fin n))).map F := by
    change (stdGaussian (EuclideanSpace ℝ ι)).map A = _
    rw [← stdGaussian_map e, Measure.map_map hA.continuous.measurable e.continuous.measurable]
  have hFm := hF.continuous.measurable
  have hc : LipschitzWith K (f ∘ F) := (hf.comp hF).weaken hcap
  dsimp only
  rw [hmap, integral_map hFm.aemeasurable hf.continuous.aestronglyMeasurable,
    Measure.map_apply hFm (measurableSet_le measurable_const ((hf.continuous.measurable.sub_const _).abs))]
  simpa [Function.comp_def, stdGaussianE_eq n] using
    GaussianLipConcen.gaussian_lipschitz_concentration (show 0 < n from hn) hK hc t ht

/-- Two-sided concentration for the actual centered Gaussian law with covariance
`S`. A strictly positive cap `K` also covers constant observables and zero
covariance. -/
theorem gaussian_lipschitz_tail {n : ℕ} (hn : 0 < n)
    (S : Matrix (Fin n) (Fin n) ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L K : ℝ≥0}
    (hf : LipschitzWith L f) (hK : 0 < K)
    (hcap : L * ‖matCLM (CFC.sqrt S)‖₊ ≤ K) {t : ℝ} (ht : 0 < t) :
    let μ := multivariateGaussian 0 S
    (μ {x | t ≤ |f x - ∫ y, f y ∂μ|}).toReal ≤
      2 * Real.exp (-t ^ 2 / (2 * (K : ℝ) ^ 2)) := by
  have hn' : 0 < Fintype.card (Fin n) := by simpa using hn
  exact affine_gaussian_lipschitz_tail hn' 0 S hf hK hcap ht

/-- Concentration under the very pushforward law of the free soft RG step.
The cap uses the square root of `Q G Qᵀ + a⁻¹ I`. -/
theorem soft_rg_lipschitz_tail {d n : ℕ} (hn : 0 < n)
    (Q : Matrix (Fin n) (Fin d) ℝ) {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.PosSemidef) {a : ℝ} (ha : 0 < a)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L K : ℝ≥0}
    (hf : LipschitzWith L f) (hK : 0 < K)
    (hcap : L * ‖matCLM (CFC.sqrt (Q * G * Qᵀ + a⁻¹ • 1))‖₊ ≤ K)
    {t : ℝ} (ht : 0 < t) :
    let μ := (multivariateGaussian 0 (jointCov G a)).map (matCLM (stepMat Q))
    (μ {x | t ≤ |f x - ∫ y, f y ∂μ|}).toReal ≤
      2 * Real.exp (-t ^ 2 / (2 * (K : ℝ) ^ 2)) := by
  dsimp only
  rw [(soft_rg_step_law Q hG ha).2.2]
  exact gaussian_lipschitz_tail hn _ hf hK hcap ht

private theorem gaussian_coordinate_mgf {n : ℕ} (i : Fin n) :
    HasSubgaussianMGF (fun x : Fin n → ℝ => x i) 1 (GaussianMeasure.stdGaussianPi n) := by
  refine ⟨GaussianMeasure.integrable_exp_mul_eval_stdGaussianPi i, fun t => ?_⟩
  rw [GaussianMeasure.mgf_eval_stdGaussianPi]
  simp

private theorem quadraticForm_eq_dot {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : HansonWright.quadraticForm A x = x ⬝ᵥ (A *ᵥ x) := by
  simp only [HansonWright.quadraticForm, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Hanson–Wright for the observable `xᵀ A x` of the centered Gaussian with
covariance `S`. The norms are those of `(√S)ᵀ A √S` in white coordinates. -/
theorem gaussian_quadratic_tail {n : ℕ} (S A : Matrix (Fin n) (Fin n) ℝ)
    (hF : 0 < HansonWright.frobeniusNorm ((CFC.sqrt S)ᵀ * A * CFC.sqrt S))
    (hO : 0 < HansonWright.operatorNorm ((CFC.sqrt S)ᵀ * A * CFC.sqrt S))
    {t : ℝ} (ht : 0 ≤ t) :
    let μ := multivariateGaussian 0 S
    let q := fun x : EuclideanSpace ℝ (Fin n) => HansonWright.quadraticForm A x.ofLp
    let T := (CFC.sqrt S)ᵀ * A * CFC.sqrt S
    (μ {x | t ≤ |q x - ∫ y, q y ∂μ|}).toReal ≤
      2 * Real.exp (-(1 / 4096) * min (t ^ 2 / HansonWright.frobeniusNorm T ^ 2)
        (t / HansonWright.operatorNorm T)) := by
  let B := CFC.sqrt S
  let q := fun x : EuclideanSpace ℝ (Fin n) => HansonWright.quadraticForm A x.ofLp
  let W := (EuclideanSpace.equiv (Fin n) ℝ).symm
  let F := fun x => matCLM B (W x)
  let T := Bᵀ * A * B
  have hW : Measurable W := by dsimp [W]; fun_prop
  have hB : Measurable (matCLM B) := (matCLM B).continuous.measurable
  have hmap : multivariateGaussian 0 S = (GaussianMeasure.stdGaussianPi n).map F := by
    rw [centeredGaussian_map_sqrt S, ← stdGaussianE_eq n, GaussianMeasure.stdGaussianE,
      Measure.map_map hB hW]
    rfl
  have hFmap : Measurable F := hB.comp hW
  have hq : Measurable q := by
    dsimp [q, HansonWright.quadraticForm]
    fun_prop
  have hpull : ∀ x, q (F x) = HansonWright.randomQuadraticForm T (fun i w => w i) x := by
    intro x
    change HansonWright.quadraticForm A (matCLM B (W x)).ofLp = HansonWright.quadraticForm T x
    rw [quadraticForm_eq_dot, quadraticForm_eq_dot, ofLp_matCLM]
    change (B *ᵥ x) ⬝ᵥ (A *ᵥ (B *ᵥ x)) = x ⬝ᵥ (T *ᵥ x)
    rw [dotProduct_comm (B *ᵥ x), ← Matrix.transpose_transpose B,
      dot_mulVec_transpose, dotProduct_comm]
    simp only [Matrix.transpose_transpose, Matrix.mulVec_mulVec, T, Matrix.mul_assoc]
  have hep : Real.exp 1 < 3 := Real.exp_one_lt_three
  have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos _).le
  have he2 := pow_le_pow_left₀ he0 hep.le 2
  have he3 := pow_le_pow_left₀ he0 hep.le 3
  have hone : (⟨(1 : ℝ) ^ 2, sq_nonneg (1 : ℝ)⟩ : ℝ≥0) = 1 := by
    apply Subtype.ext
    change (1 : ℝ) ^ 2 = 1
    norm_num
  have hw := HansonWright.hanson_wright_inequality (K := 1) (C := 1024) (A := T)
    (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith)
    hF hO GaussianMeasure.iIndepFun_eval_stdGaussianPi
    (fun i => by rw [hone]; exact gaussian_coordinate_mgf i) ht
  change ((multivariateGaussian 0 S) {x | t ≤ |q x - ∫ y, q y ∂multivariateGaussian 0 S|}).toReal ≤ _
  rw [hmap, integral_map hFmap.aemeasurable hq.aestronglyMeasurable,
    Measure.map_apply hFmap (measurableSet_le measurable_const ((hq.sub_const _).abs))]
  have hconst : (1 : ℝ) / (4 * 1024) = 1 / 4096 := by norm_num
  simpa only [Set.preimage_setOf_eq, HansonWright.centeredQuadraticForm,
    hpull, one_pow, one_mul, hconst] using hw

/-- The quadratic observable under the exact pushed-forward coarse law. -/
theorem soft_rg_quadratic_tail {d n : ℕ}
    (Q : Matrix (Fin n) (Fin d) ℝ) {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.PosSemidef) {a : ℝ} (ha : 0 < a) (A : Matrix (Fin n) (Fin n) ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    let S := Q * G * Qᵀ + a⁻¹ • 1
    let T := (CFC.sqrt S)ᵀ * A * CFC.sqrt S
    let μ := (multivariateGaussian 0 (jointCov G a)).map (matCLM (stepMat Q))
    let q := fun x : EuclideanSpace ℝ (Fin n) => HansonWright.quadraticForm A x.ofLp
    0 < HansonWright.frobeniusNorm T → 0 < HansonWright.operatorNorm T →
    (μ {x | t ≤ |q x - ∫ y, q y ∂μ|}).toReal ≤
      2 * Real.exp (-(1 / 4096) * min (t ^ 2 / HansonWright.frobeniusNorm T ^ 2)
        (t / HansonWright.operatorNorm T)) := by
  dsimp only
  rw [(soft_rg_step_law Q hG ha).2.2]
  intro hF hO
  exact gaussian_quadratic_tail _ A hF hO ht

#print axioms stdGaussianE_eq
#print axioms centeredGaussian_map_sqrt
#print axioms gaussian_lipschitz_tail
#print axioms affine_gaussian_lipschitz_tail
#print axioms soft_rg_lipschitz_tail
#print axioms gaussian_coordinate_mgf
#print axioms quadraticForm_eq_dot
#print axioms gaussian_quadratic_tail
#print axioms soft_rg_quadratic_tail

end MathIR.YM.BalabanGaussianConcentration
