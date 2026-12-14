import MathIR.YM.WilsonCubeDefectResponse
import MathIR.YM.SU2ProductHaarThermodynamicAndLoopEqBridge
import Mathlib.Probability.Moments.Variance

/-! Exact signed decomposition of the Wilson cube susceptibility by periodic
separation and face orientations, including all wrapping displacements. -/
open MeasureTheory ProbabilityTheory
open MathIR.YM.SU2WilsonFreeEnergy MathIR.YM.SU2PhysicalWilson MathIR.YM.SU2PeriodicTorus4D
open MathIR.YM.WilsonCubeDefectResponse
namespace MathIR.YM.WilsonCubeCovarianceShells
noncomputable section

abbrev Face (L : ℕ) (h : 2 ≤ L) := Fin (box L h).P
abbrev law (L : ℕ) (h : 2 ≤ L) (b : ℝ) := wilsonMeasure b (box L h) (μ L h)
local instance prob (L : ℕ) (h : 2 ≤ L) : IsProbabilityMeasure (μ L h) := isProbabilityMeasure_prodHaarMeasure _ _

def faceTrace (L : ℕ) (h : 2 ≤ L) (p : Face L h) (U : GaugeConfig (box L h).E) :=
  halfTr (plaqHolonomy (box L h) U p)

def pairCov (L : ℕ) (h : 2 ≤ L) (b : ℝ) (p q : Face L h) :=
  cov[fun U => 1-faceTrace L h p U, fun U => 1-faceTrace L h q U; law L h b]

theorem variance_sum_pairs (L : ℕ) (h : 2 ≤ L) (b : ℝ) :
    wilsonVar b (box L h) (μ L h) (totalPlaq (box L h)) =
      ∑ p, ∑ q, pairCov L h b p q := by
  let Λ := box L h
  let ν := law L h b
  let f := faceTrace L h
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_wilsonMeasure _ _ _
  have hf (p) : MemLp (f p) 2 ν := by
    have hc := continuous_halfTr.comp (continuous_plaqHolonomy Λ p)
    exact hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have pair (p q) : pairCov L h b p q = cov[f p, f q; ν] := by
    change cov[fun U => 1-f p U,fun U => 1-f q U;ν] = _
    rw [covariance_const_sub_left ((hf p).integrable (by norm_num)),
      covariance_const_sub_right ((hf q).integrable (by norm_num)), neg_neg]
  simp_rw [pair]
  rw [← covariance_sum_sum hf hf]
  have hfSum : (∑ p, f p) = totalPlaq Λ := by ext U; simp [f,faceTrace,totalPlaq,Finset.sum_apply,Λ]; rfl
  rw [hfSum,covariance_self (continuous_totalPlaq Λ).aemeasurable,
    variance_eq_integral (continuous_totalPlaq Λ).aemeasurable]
  unfold wilsonVar
  rw [←integral_wilsonMeasure_eq_wilsonExpect,←integral_wilsonMeasure_eq_wilsonExpect]

/-- Signed shortest displacement; a tie on an even side takes the positive representative. -/
def cyclicOffset (L x y : ℕ) : ℤ :=
  let d := (y+L-x)%L
  if 2*d ≤ L then (d:ℤ) else (d:ℤ)-L

abbrev Label := (ℤ × ℤ × ℤ × ℤ) × Fin 6 × Fin 6

def label (L : ℕ) (h : 2 ≤ L) (p q : Face L h) : Label :=
  let (x,i) := (torusPlaqEquiv L L L L).symm p
  let (y,j) := (torusPlaqEquiv L L L L).symm q
  ((cyclicOffset L x.1 y.1, cyclicOffset L x.2.1 y.2.1,
    cyclicOffset L x.2.2.1 y.2.2.1, cyclicOffset L x.2.2.2 y.2.2.2),i,j)

def classes (L : ℕ) (h : 2 ≤ L) : Finset Label :=
  Finset.univ.image fun pq : Face L h × Face L h => label L h pq.1 pq.2

def contribution (L : ℕ) (h : 2 ≤ L) (b : ℝ) (c : Label) :=
  ∑ p, ∑ q, if label L h p q = c then pairCov L h b p q else 0

theorem sum_classes (L : ℕ) (h : 2 ≤ L) (b : ℝ) (K : Finset Label) (hk : classes L h ⊆ K) :
    ∑ c ∈ K, contribution L h b c = wilsonVar b (box L h) (μ L h) (totalPlaq (box L h)) := by
  rw [variance_sum_pairs]
  unfold contribution
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  have hmem : label L h p q ∈ K := hk (Finset.mem_image.mpr ⟨(p,q),Finset.mem_univ _,rfl⟩)
  simp [hmem]

def commonClasses (L : ℕ) (h : 2 ≤ L) := classes L h ∪ classes (2*L) (by omega)

def contrast (L : ℕ) (h : 2 ≤ L) (b : ℝ) (c : Label) :=
  16*contribution L h b c - contribution (2*L) (by omega) b c

theorem response_by_class (L : ℕ) (h : 2 ≤ L) (β : ℝ) :
    HasDerivAt (fun t => 96*(L:ℝ)^4*(meanDefect (2*L) (by omega) t-meanDefect L h t))
      (∑ c ∈ commonClasses L h, contrast L h β c) β := by
  have hh := slopeResponse L h β
  simpa only [contrast,Finset.sum_sub_distrib,←Finset.mul_sum,
    sum_classes L h β _ (Finset.subset_union_left (s₂ := classes (2*L) (by omega))),
    sum_classes (2*L) (by omega) β _ (Finset.subset_union_right (s₁ := classes L h)), commonClasses] using hh

private theorem expect_cont (L : ℕ) (h : 2 ≤ L) (f : GaugeConfig (box L h).E → ℝ)
    (hf : Continuous f) {M : ℝ} (hm : ∀ U, |f U| ≤ M) :
    Continuous (fun t => wilsonExpect t (box L h) (μ L h) f) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact ((wilsonZ_hasDerivAt t _ _).continuousAt.inv₀ (wilsonZ_pos t _ _).ne').mul
    (hasDerivAt_integral_mul_wilsonBoltzmann t _ _ f hf.aestronglyMeasurable hm).continuousAt

private theorem pair_cont (L : ℕ) (h : 2 ≤ L) (p q : Face L h) :
    Continuous (fun t => pairCov L h t p q) := by
  let f (i : Face L h) (U : GaugeConfig (box L h).E) := 1-faceTrace L h i U
  have hc (i) : Continuous (f i) :=
    continuous_const.sub (continuous_halfTr.comp (continuous_plaqHolonomy _ i))
  have hb (i U) : |f i U| ≤ 2 := by
    have hh := halfTr_mem_Icc (plaqHolonomy (box L h) U i)
    change |1-halfTr _| ≤ 2
    exact abs_le.mpr ⟨by linarith [hh.2],by linarith [hh.1]⟩
  have he (t) : pairCov L h t p q =
      wilsonExpect t (box L h) (μ L h) (fun U => f p U * f q U) -
      wilsonExpect t (box L h) (μ L h) (f p) * wilsonExpect t (box L h) (μ L h) (f q) := by
    have hLp (i) : MemLp (f i) 2 (law L h t) :=
      (hc i).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [←integral_wilsonMeasure_eq_wilsonExpect,←integral_wilsonMeasure_eq_wilsonExpect,
      ←integral_wilsonMeasure_eq_wilsonExpect]
    exact covariance_eq_sub (hLp p) (hLp q)
  simp_rw [he]
  apply Continuous.sub _ ((expect_cont L h _ (hc p) (hb p)).mul (expect_cont L h _ (hc q) (hb q)))
  apply expect_cont L h _ ((hc p).mul (hc q)) (M := 2*2)
  intro U
  change |f p U * f q U| ≤ 2*2
  rw [abs_mul]
  exact mul_le_mul (hb p U) (hb q U) (abs_nonneg _) (by norm_num)

private theorem contribution_cont (L : ℕ) (h : 2 ≤ L) (c : Label) :
    Continuous (fun t => contribution L h t c) := by
  apply continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ => ?_
  by_cases he : label L h p q = c
  · simpa only [if_pos he] using pair_cont L h p q
  · simp only [if_neg he]; exact continuous_const

theorem class_cont (L : ℕ) (h : 2 ≤ L) (c : Label) :
    Continuous (fun t => contrast L h t c) :=
  ((contribution_cont L h c).const_mul 16).sub (contribution_cont (2*L) (by omega) c)

private theorem trace_zero (L : ℕ) (h : 2 ≤ L) : traceSum L h 0 = 0 := by
  unfold traceSum
  rw [wilsonExpect_zero]
  apply MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq.integral_totalPlaq_canonicalHaar_eq_zero
  intro p
  let Λ := box L h
  have hinj : Function.Injective (Λ.plaqEdges p) :=
    (torusEdgeEquiv L L L L).injective.comp
      (MathIR.YM.SU2PeriodicTorus4DFreeEnergyAndConditionalGap.torusPlaqEdge_injective h h h h _)
  exact ⟨Λ.plaqEdges p 0, Or.inl ⟨rfl,hinj.ne (by decide),hinj.ne (by decide),hinj.ne (by decide)⟩⟩

/-- Each matched displacement/plane class is integrated with its sign and the
exact triangular coupling weight. -/
def integratedClass (L : ℕ) (h : 2 ≤ L) (β : ℝ) (c : Label) :=
  ∫ t in (0:ℝ)..β, (β-t)*contrast L h t c

theorem cube_eq_classes (L : ℕ) (h : 2 ≤ L) (β : ℝ) :
    SU2WilsonBoxPurity.cubeDeficit L β = ∑ c ∈ commonClasses L h, integratedClass L h β c := by
  let K := commonClasses L h
  let F := fun t => 96*(L:ℝ)^4*(meanDefect (2*L) (by omega) t-meanDefect L h t)
  let G := fun t => ∑ c ∈ K, contrast L h t c
  have hd (t) : HasDerivAt F (G t) t := response_by_class L h t
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hg : Continuous G := continuous_finsetSum _ fun c _ => class_cont L h c
  have hf0 : F 0 = 0 := by simp [F,meanDefect,trace_zero]
  have hw : Continuous (fun t : ℝ => (β-t)*G t) := (continuous_const.sub continuous_id).mul hg
  have hp (t : ℝ) : HasDerivAt (fun u => (u-β)*F u) (F t-(β-t)*G t) t := by
    have hw' : HasDerivAt (fun u : ℝ => u-β) 1 t := (hasDerivAt_id t).sub_const β
    have hv := hw'.mul (hd t)
    convert hv using 1
    all_goals first | rfl | (change F t-(β-t)*G t = 1*F t+(t-β)*G t; ring)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := β)
    (fun t _ => hp t) ((hc.sub hw).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hw.intervalIntegrable _ _)] at hh
  simp only [sub_self,zero_mul,hf0,mul_zero] at hh
  rw [defectIntegral,← intervalIntegral.integral_const_mul]
  change (∫ t in (0:ℝ)..β, F t) = _
  rw [sub_eq_zero.mp hh]
  simp only [G,Finset.mul_sum]
  apply intervalIntegral.integral_finsetSum
  intro c _
  exact ((continuous_const.sub continuous_id).mul (class_cont L h c)).intervalIntegrable _ _

/-- Once chosen classes have been controlled, this is the exact remaining signed
budget for all other displacements and orientations. -/
theorem seed_iff_residual (L : ℕ) (h : 2 ≤ L) (β : ℝ) (near : Finset Label)
    (hn : near ⊆ commonClasses L h) :
    SU2WilsonBoxPurity.cubeDeficit L β ≤ 1/30000 ↔
    ∑ c ∈ commonClasses L h \ near, integratedClass L h β c ≤
      1/30000 - ∑ c ∈ near, integratedClass L h β c := by
  rw [cube_eq_classes, le_sub_iff_add_le, Finset.sum_sdiff hn]

#print axioms seed_iff_residual
#print axioms variance_sum_pairs
#print axioms response_by_class
#print axioms cube_eq_classes
end
end MathIR.YM.WilsonCubeCovarianceShells
