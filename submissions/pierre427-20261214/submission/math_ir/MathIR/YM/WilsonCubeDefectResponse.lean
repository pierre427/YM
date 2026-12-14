import MathIR.YM.SU2WilsonBoxCouplingSensitivity
open MeasureTheory
open MathIR.YM.SU2WilsonBoxPurity MathIR.YM.SU2PhysicalWilson MathIR.YM.SU2WilsonFreeEnergy
open MathIR.YM.SU2PeriodicTorus4D MathIR.YM.SU2CanonicalHaarWeylUnification
noncomputable section
namespace MathIR.YM.WilsonCubeDefectResponse
abbrev box (L : ℕ) (h : 2 ≤ L) := periodicTorus4D L L L L h h h h
abbrev μ (L : ℕ) (h : 2 ≤ L) := prodHaarMeasure (box L h).E canonicalHaarSU2
local instance (L : ℕ) (h : 2 ≤ L) : IsProbabilityMeasure (μ L h) := isProbabilityMeasure_prodHaarMeasure _ _
def traceSum (L : ℕ) (h : 2 ≤ L) (b : ℝ) := wilsonExpect b (box L h) (μ L h) (totalPlaq (box L h))
def meanDefect (L : ℕ) (h : 2 ≤ L) (b : ℝ) := 1-traceSum L h b/(6*(L:ℝ)^4)
private theorem part (L : ℕ) (h : 2 ≤ L) (b : ℝ) :
    partition (cube L) b = wilsonZ b (box L h) (μ L h) := by
  unfold partition
  rw [dif_pos (show ∀ i, 2 ≤ cube L i from fun _ => h)]
  rfl
theorem defectIntegral (L : ℕ) (h : 2 ≤ L) (β : ℝ) :
    cubeDeficit L β = 96*(L:ℝ)^4 *
      ∫ t in (0:ℝ)..β, meanDefect (2*L) (by omega) t - meanDefect L h t := by
  have h2 : 2 ≤ 2*L := by omega
  let F := fun t => 16*traceSum L h t-traceSum (2*L) h2 t
  have hd (t : ℝ) : HasDerivAt (cubeDeficit L) (F t) t := by
    change HasDerivAt (fun u => 16*Real.log (partition (cube L) u)-Real.log (partition (cube (2*L)) u)) _ t
    simp_rw [part L h,part (2*L) h2]
    exact ((wilson_logZ_hasDerivAt t _ _).const_mul 16).sub (wilson_logZ_hasDerivAt t _ _)
  have hc (n : ℕ) (hn : 2 ≤ n) : Continuous (traceSum n hn) :=
    continuous_iff_continuousAt.mpr fun t => (wilson_expect_totalPlaq_hasDerivAt t _ _).continuousAt
  have hz : cubeDeficit L 0 = 0 := by
    change 16*Real.log (partition (cube L) 0)-Real.log (partition (cube (2*L)) 0) = 0
    rw [part L h,part _ h2,wilsonZ_zero,wilsonZ_zero]; norm_num
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := β)
    (fun t _ => hd t) (((hc L h).const_mul 16).sub (hc _ h2) |>.intervalIntegrable _ _)
  rw [hz,sub_zero] at hint
  rw [←hint,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp [F,meanDefect]; push_cast
  have hp : (L:ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  field_simp; ring
/-- Derivative of the finite-size contrast is the difference of the extensive
susceptibilities. Each individual total-trace variance equals total-defect variance. -/
theorem slopeResponse (L : ℕ) (h : 2 ≤ L) (β : ℝ) :
    HasDerivAt (fun t => 96*(L:ℝ)^4*(meanDefect (2*L) (by omega) t-meanDefect L h t))
      (16*wilsonVar β (box L h) (μ L h) (totalPlaq (box L h)) -
       wilsonVar β (box (2*L) (by omega)) (μ (2*L) (by omega)) (totalPlaq (box (2*L) (by omega)))) β := by
  have h2 : 2 ≤ 2*L := by omega
  have he : (fun t => 96*(L:ℝ)^4*(meanDefect (2*L) h2 t-meanDefect L h t)) =
      fun t => 16*traceSum L h t-traceSum (2*L) h2 t := by
    funext t
    dsimp [meanDefect]; push_cast
    have hp : (L:ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
    field_simp; ring
  rw [he]
  exact ((wilson_expect_totalPlaq_hasDerivAt β _ _).const_mul 16).sub
    (wilson_expect_totalPlaq_hasDerivAt β _ _)

theorem seed_iff (L : ℕ) (h : 2 ≤ L) (β : ℝ) :
    cubeDeficit L β ≤ 1/30000 ↔
    (∫ t in (0:ℝ)..β, meanDefect (2*L) (by omega) t - meanDefect L h t)
      ≤ 1/(2880000*(L:ℝ)^4) := by
  have hpos : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  rw [defectIntegral L h,le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  constructor <;> intro hh <;> linarith only [hh]
#print axioms seed_iff
#print axioms slopeResponse
#print axioms defectIntegral
end MathIR.YM.WilsonCubeDefectResponse
