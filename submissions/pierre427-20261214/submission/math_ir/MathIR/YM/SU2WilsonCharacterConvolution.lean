import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import MathIR.YM.SU2SpinCharacter
import MathIR.YM.SU2AxialBlockingFiberConvolutionBridge
import MathIR.YM.SU2WilsonConditionalCharacterBudget

/-!
# Convolution of the actual scalar Wilson characters

Transfer the imported spin representations along the quaternion-to-matrix
map. Mathlib's Schur lemma for irreducible representations supplies the
premises of the existing Haar convolution proof.
-/

set_option autoImplicit false

noncomputable section

namespace MathIR.YM.SU2WilsonCharacterConvolution

open scoped Matrix
open MeasureTheory
open MathIR.Bridge.CompactGroupOSInstantiation (SU2Mat)
open MathIR.Bridge.OSHilbertAndPeterWeyl
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2WeylCharacter
open MathIR.YM.SU2ProductHaarWilsonAreaLaw
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.SU2SpinCharacter
open MathIR.YM.SU2MultiPlaquetteHaarPolymer
open MathIR.YM.SU2WilsonConditionalCharacterBudget
open MathIR.YM.SU2AxialBlockingFiberConvolution (haarConv haarConv_char_self haarConv_char_inequiv)

def toMatrixSU2 : SU2 →* SU2Spin.SU2 where
  toFun q := ⟨q.toMat2, Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨Matrix.mem_unitaryGroup_iff'.mpr (by
      rw [Matrix.star_eq_conjTranspose]; exact q.toMat2_unitary), q.toMat2_det_one⟩⟩
  map_one' := by
    apply Subtype.ext
    change SU2.toMat2 SU2.one = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SU2.toMat2, SU2.one]
  map_mul' p q := Subtype.ext (SU2.toMat2_mul p q)

theorem toMatrixSU2_surjective : Function.Surjective toMatrixSU2 := by
  intro g
  obtain ⟨hgU, hgdet⟩ := Matrix.mem_specialUnitaryGroup_iff.mp g.2
  let U : SU2Mat :=
    ⟨g.val, Matrix.mem_unitaryGroup_iff.mp hgU, Matrix.mem_unitaryGroup_iff'.mp hgU, hgdet⟩
  refine ⟨su2MatToSU2 U, Subtype.ext ?_⟩
  change (su2MatToSU2 U).toMat2 = U.val
  rw [← su2ToSU2Mat_val, su2MatToSU2_left_inv]

theorem continuous_toMatrixSU2 : Continuous toMatrixSU2 := by
  apply continuous_induced_rng.2
  change Continuous SU2.toMat2
  apply continuous_matrix
  intro i j
  have h0 := Complex.continuous_ofReal.comp continuous_a0
  have h1 := Complex.continuous_ofReal.comp continuous_a1
  have h2 := Complex.continuous_ofReal.comp continuous_a2
  have h3 := Complex.continuous_ofReal.comp continuous_a3
  fin_cases i <;> fin_cases j
  · exact h0.add (h3.const_mul Complex.I)
  · exact h2.add (h1.const_mul Complex.I)
  · exact h2.neg.add (h1.const_mul Complex.I)
  · exact h0.sub (h3.const_mul Complex.I)

/-- The spin-`n/2` matrix representation of the quaternion Wilson group. -/
def wilsonSpinMatrix (n : ℕ) : SU2 →* Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (spinMatrix n).comp toMatrixSU2

/-- The scalar polynomial used by the Wilson conditional density is the
trace of the transported concrete spin representation. -/
theorem trace_wilsonSpinMatrix (n : ℕ) (q : SU2) :
    (wilsonSpinMatrix n q).trace = (su2CharOnSU2 n q : ℂ) := by
  change spinCharacter n (toMatrixSU2 q) = _
  rw [su2Spin_character_eq_U, su2CharOnSU2_eq_chebyshevU_eval]
  have h : su2HalfTr (toMatrixSU2 q) = SU2.halfTr q := by
    simp [su2HalfTr, toMatrixSU2, SU2.toMat2, SU2.halfTr, Complex.mul_re]
  rw [h]

theorem wilsonSpinMatrix_unitary (n : ℕ) : IsUnitaryRep (wilsonSpinMatrix n) := by
  intro q
  have h := (SU2Spin.spinRep n (toMatrixSU2 q)).2
  exact ⟨Matrix.mem_unitaryGroup_iff.mp h, Matrix.mem_unitaryGroup_iff'.mp h⟩

theorem wilsonSpinMatrix_integrable (n m : ℕ) :
    HaarMatrixIntegrable su2Haar (wilsonSpinMatrix n) (wilsonSpinMatrix m) := by
  have h (k : ℕ) : Continuous (wilsonSpinMatrix k) :=
    (SU2Spin.continuous_spinRep (n := k)).comp continuous_toMatrixSU2
  intro i j k l
  exact (((continuous_apply j).comp ((continuous_apply i).comp (h n))).mul
    (continuous_star.comp ((continuous_apply l).comp ((continuous_apply k).comp (h m))))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private def spinIntertwiner {n m : ℕ} (T : Matrix (Fin (n + 1)) (Fin (m + 1)) ℂ)
    (hT : ∀ g, wilsonSpinMatrix n g * T = T * wilsonSpinMatrix m g) :
    Representation.IntertwiningMap (SU2Spin.spinRepresentation m) (SU2Spin.spinRepresentation n) where
  toLinearMap := T.toLin'
  isIntertwining' g := by
    obtain ⟨u, rfl⟩ := toMatrixSU2_surjective g
    simp only [SU2Spin.spinRepresentation, MonoidHom.coe_mk, OneHom.coe_mk, ← Matrix.toLin'_mul]
    exact congrArg Matrix.toLin' (hT u).symm

theorem wilsonSpinMatrix_schur_same (n : ℕ) (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hT : ∀ g, wilsonSpinMatrix n g * T = T * wilsonSpinMatrix n g) :
    ∃ c : ℂ, T = c • 1 := by
  letI := SU2Spin.spinRepresentation_isIrreducible (n := n)
  obtain ⟨c, hc⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := SU2Spin.spinRepresentation n)).surjective (spinIntertwiner T hT)
  refine ⟨c, Matrix.toLin'.injective ?_⟩
  have h := congrArg Representation.IntertwiningMap.toLinearMap hc
  change c • LinearMap.id = T.toLin' at h
  simpa [Matrix.toLin'_one] using h.symm

theorem wilsonSpinMatrix_schur_distinct {n m : ℕ} (hnm : n ≠ m)
    (T : Matrix (Fin (n + 1)) (Fin (m + 1)) ℂ)
    (hT : ∀ g, wilsonSpinMatrix n g * T = T * wilsonSpinMatrix m g) :
    T = 0 := by
  letI := SU2Spin.spinRepresentation_isIrreducible (n := n)
  letI := SU2Spin.spinRepresentation_isIrreducible (n := m)
  rcases Representation.IsIrreducible.bijective_or_eq_zero (spinIntertwiner T hT) with h | h
  · have hd := (LinearEquiv.ofBijective (spinIntertwiner T hT).toLinearMap h).finrank_eq
    simp at hd
    exact (hnm (by omega)).elim
  · apply Matrix.toLin'.injective
    simpa [spinIntertwiner] using congrArg Representation.IntertwiningMap.toLinearMap h

/-- The class polynomials used by the Wilson link density diagonalize Haar
convolution. This matches the normalized Haar on the same Wilson group. -/
theorem haarConv_wilsonCharacters (n m : ℕ) (v : SU2) :
    haarConv su2Haar (fun u => (su2CharOnSU2 n u : ℂ)) (fun u => (su2CharOnSU2 m u : ℂ)) v =
      if n = m then (1 / (n + 1 : ℂ)) * (su2CharOnSU2 n v : ℂ) else 0 := by
  simp_rw [← trace_wilsonSpinMatrix]
  by_cases h : n = m
  · subst m
    rw [if_pos rfl]
    simpa only [Nat.cast_succ] using
      haarConv_char_self su2Haar (Nat.succ_pos n) (wilsonSpinMatrix_unitary n)
        (wilsonSpinMatrix_integrable n n) (wilsonSpinMatrix_schur_same n) v
  · rw [if_neg h]
    exact haarConv_char_inequiv su2Haar (wilsonSpinMatrix_unitary m)
      (wilsonSpinMatrix_integrable n m) (wilsonSpinMatrix_schur_distinct h) v

/-- Haar convolution acts diagonally on two uniformly absolutely summable
character series. The summable majorants justify integration before summing. -/
theorem haarConv_wilsonCharacterSeries {f g : SU2 → ℂ} (a b : ℕ → ℂ)
    (hf : ∀ u, HasSum (fun n : ℕ => a n * (su2CharOnSU2 n u : ℂ)) (f u))
    (hg : ∀ u, HasSum (fun n : ℕ => b n * (su2CharOnSU2 n u : ℂ)) (g u))
    {A B : ℕ → ℝ} (hA : Summable A) (hB : Summable B)
    (ha : ∀ n u, ‖a n * (su2CharOnSU2 n u : ℂ)‖ ≤ A n)
    (hb : ∀ n u, ‖b n * (su2CharOnSU2 n u : ℂ)‖ ≤ B n) (v : SU2) :
    haarConv su2Haar f g v =
      ∑' n : ℕ, a n * b n * ((1 / (n + 1 : ℂ)) * (su2CharOnSU2 n v : ℂ)) := by
  let F (p : ℕ × ℕ) (u : SU2) := (a p.1 * (su2CharOnSU2 p.1 u : ℂ)) *
    (b p.2 * (su2CharOnSU2 p.2 (u⁻¹ * v) : ℂ))
  have H : Summable (fun p : ℕ × ℕ => A p.1 * B p.2) :=
    hA.mul_of_nonneg hB (fun n => (norm_nonneg _).trans (ha n 1))
      (fun n => (norm_nonneg _).trans (hb n 1))
  have hbound (p : ℕ × ℕ) (u : SU2) : ‖F p u‖ ≤ A p.1 * B p.2 := by
    dsimp [F]
    rw [norm_mul]
    exact mul_le_mul (ha _ _) (hb _ _) (norm_nonneg _) ((norm_nonneg _).trans (ha _ u))
  have hF (p : ℕ × ℕ) : Integrable (F p) su2Haar := by
    have hc (n : ℕ) : Continuous (fun u : SU2 => (su2CharOnSU2 n u : ℂ)) := by
      rw [show (fun u : SU2 => (su2CharOnSU2 n u : ℂ)) =
          fun u => (wilsonSpinMatrix n u).trace from (funext (trace_wilsonSpinMatrix n)).symm]
      exact continuous_finsetSum _ fun i _ =>
        (continuous_apply i).comp ((continuous_apply i).comp
          ((SU2Spin.continuous_spinRep (n := n)).comp continuous_toMatrixSU2))
    have hM : Measurable (F p) :=
      (measurable_const.mul (hc p.1).measurable).mul (measurable_const.mul
        ((hc p.2).measurable.comp (measurable_inv.mul_const v)))
    exact Integrable.of_bound hM.aestronglyMeasurable _ (.of_forall (hbound p))
  have hnorm : Summable (fun p => ∫ u, ‖F p u‖ ∂su2Haar) :=
    H.of_nonneg_of_le (fun p => integral_nonneg fun u => norm_nonneg (F p u)) fun p => by
      simpa using integral_mono (hF p).norm (integrable_const (A p.1 * B p.2)) (hbound p)
  have hterm (p : ℕ × ℕ) : ∫ u, F p u ∂su2Haar =
      if p.1 = p.2 then a p.1 * b p.2 * ((1 / (p.1 + 1 : ℂ)) * (su2CharOnSU2 p.1 v : ℂ)) else 0 := by
    simp only [F, mul_mul_mul_comm (a p.1), integral_const_mul]
    change a p.1 * b p.2 * haarConv su2Haar
      (fun u => (su2CharOnSU2 p.1 u : ℂ)) (fun u => (su2CharOnSU2 p.2 u : ℂ)) v = _
    rw [haarConv_wilsonCharacters]
    split_ifs <;> simp
  unfold haarConv
  have hp (u : SU2) : f u * g (u⁻¹ * v) = ∑' p : ℕ × ℕ, F p u :=
    ((hf u).mul (hg (u⁻¹ * v)) (H.of_norm_bounded (fun p => hbound p u))).tsum_eq.symm
  simp_rw [hp]
  rw [← integral_tsum_of_summable_integral_norm hF hnorm]
  have hsum : Summable (fun p => ∫ u, F p u ∂su2Haar) :=
    hnorm.of_norm_bounded fun p => norm_integral_le_integral_norm _
  rw [hsum.tsum_prod]
  refine tsum_congr fun n => ?_
  rw [tsum_eq_single n]
  · simp [hterm]
  · intro m hm
    simp [hterm, hm.symm]

/-- The exact Haar convolution of two normalized central Wilson tilts.
Their scalar character coefficients multiply with the representation
dimension in the denominator. -/
theorem haarConv_normalizedWilsonTilts (z w : ℝ) (v : SU2) :
    haarConv su2Haar
      (fun u => ((Real.exp (z * SU2.halfTr u) / wilsonCharCoeff z 0 : ℝ) : ℂ))
      (fun u => ((Real.exp (w * SU2.halfTr u) / wilsonCharCoeff w 0 : ℝ) : ℂ)) v =
      ∑' n : ℕ, (plaqSpinCoeff z n : ℂ) * (plaqSpinCoeff w n : ℂ) *
        ((1 / (n + 1 : ℂ)) * (su2CharOnSU2 n v : ℂ)) := by
  refine haarConv_wilsonCharacterSeries _ _
    (fun u => ?_) (fun u => ?_) (summable_plaqSpinMajorant z) (summable_plaqSpinMajorant w)
    (fun n u => ?_) (fun n u => ?_) v
  · simpa only [Complex.ofReal_mul] using Complex.hasSum_ofReal.mpr (wilson_exp_halfTr_div_c0_hasSum z u)
  · simpa only [Complex.ofReal_mul] using Complex.hasSum_ofReal.mpr (wilson_exp_halfTr_div_c0_hasSum w u)
  · simpa only [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs] using
      abs_plaqSpinCoeff_mul_char_le z n u
  · simpa only [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs] using
      abs_plaqSpinCoeff_mul_char_le w n u

#print axioms trace_wilsonSpinMatrix
#print axioms haarConv_wilsonCharacters
#print axioms haarConv_wilsonCharacterSeries
#print axioms haarConv_normalizedWilsonTilts

/-- The actual spin representations of SU(2), transported to the quaternion Wilson group,
form a `FiniteIrrepFamily` for the Wilson Haar measure `su2Haar`. This instantiates the
abstract hypothesis structure of `SU2AxialBlockingFiberConvolution` for the real group,
so its finite character-expansion results apply to genuine SU(2) characters. -/
def wilsonSpinFamily :
    MathIR.YM.SU2AxialBlockingFiberConvolution.FiniteIrrepFamily ℕ SU2 su2Haar where
  dim n := n + 1
  dim_pos n := Nat.succ_pos n
  rep := wilsonSpinMatrix
  unitary := wilsonSpinMatrix_unitary
  integrable := wilsonSpinMatrix_integrable
  irred := wilsonSpinMatrix_schur_same
  inequiv := fun h => wilsonSpinMatrix_schur_distinct h

/-- Each character of `wilsonSpinFamily` is the scalar Wilson character `su2CharOnSU2`. -/
theorem wilsonSpinFamily_trace (a : ℕ) (q : SU2) :
    (wilsonSpinFamily.rep a q).trace = (su2CharOnSU2 a q : ℂ) :=
  trace_wilsonSpinMatrix a q

/-- Reflection positivity (positive-definiteness on `g⁻¹ h`) of any truncated SU(2)
character expansion with nonnegative coefficients, for the genuine spin characters. -/
theorem wilsonSpin_finiteCharExpansion_posDef (S : Finset ℕ) (c : ℕ → ℝ)
    (hc : ∀ a ∈ S, 0 ≤ c a) {m : ℕ} (z : Fin m → ℂ) (g : Fin m → SU2) :
    0 ≤ (∑ i : Fin m, ∑ j : Fin m, star (z i) * z j *
      MathIR.YM.SU2AxialBlockingFiberConvolution.finiteCharExpansion wilsonSpinFamily S
        (fun a => (c a : ℂ)) ((g i)⁻¹ * g j)).re :=
  MathIR.YM.SU2AxialBlockingFiberConvolution.finite_char_expansion_posDef
    wilsonSpinFamily S c hc z g

end MathIR.YM.SU2WilsonCharacterConvolution
