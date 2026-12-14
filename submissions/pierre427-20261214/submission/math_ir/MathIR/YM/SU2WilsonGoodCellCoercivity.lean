import MathIR.YM.SU2WilsonGoodEndpointLocalization
import MathIR.YM.SU2WilsonOrbitCellCoercivity
import MathIR.YM.SU2SlabLocalDensityRatio
import MathIR.YM.SU2ToronCapTwoTime

/-!
# Surviving-pair energy on Wilson cells

The kinetic likelihood compares two starting slices in total link chord
distance. The comparison survives further Markov steps. At an even lag the
good-cell return probability is at least the square of its stationary mass.
On a finite disjoint partition, the same pair energy is the sum of
ordered rectangle energies. A product comparison on each rectangle
controls the conditional variances weighted by incident comparison mass
and the weighted squared differences of the cell means.
-/

set_option autoImplicit false

open MeasureTheory Filter
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.SU2SlabLocalDensityRatio
open MathIR.YM.SU2WilsonGoodEndpointLocalization
open MathIR.YM.SU2WilsonNestedBlockingInstantiation (doobDissip)
open MathIR.YM.SU2UnitaryTraceChessboardEscape (l2Inner_sq_le_l2NormSq_mul)
open MathIR.YM.SU2ThreeSliceBadExteriorVariance
open MathIR.YM.SU2MultiSliceFiberTemporalGain
open MathIR.YM.SU2WilsonBadExteriorEscape
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.ResamplingTransferComparator
open MathIR.YM.R2ZeroModeH2CoarseTransitionBridge
open MathIR.YM.SU2JointRefLocalVariance
open MathIR.YM.SU2ToronCapTwoTime
open MathIR.YM.SU2WilsonOrbitCellCoercivity
open MathIR.YM.SU2GlobalInvBetaSingleLinkPoincare
open MathIR.YM.R2ZeroModeH2ChangeOfMeasureBridge
open MathIR.YM.R2ZeroModeCoordinate
open MathIR.YM.R2Assembly
open MathIR.YM.R2ZeroModeH2
open MathIR.YM.R2ZeroModeH2TransverseBandBridge

namespace MathIR.YM.SU2WilsonGoodCellCoercivity

noncomputable section

variable {β : ℝ}

variable {L : ℕ} [NeZero L]
local notation "Slice" => spatialTorus3D L
local notation "Cfg" => SpatialConfig Slice
local notation "Obs" => BoundedMeasurableObs Cfg

/-- Expand the restricted square on the actual stationary pair law. -/
private theorem goodPairDissip_eq_polynomial
    (E : PrincipalEigenpair Slice β) (k : ℕ) (G : Set Cfg) (hG : MeasurableSet G) (f : Obs) :
    let I := indObs G hG
    let g := I * f
    let h := I * f.pow 2
    let P := (doobMarkovOp E)^[k]
    goodPairDissip E k G hG f = (1 / 2 : ℝ) *
      ∫ U, (h U * P I U + I U * P h U - 2 * (g U * P g U)) ∂(groundStateMeasure E) := by
  intro I g h P
  let μ := kStepThreeSliceLaw E k
  let π := groundStateMeasure E
  have hi (u v : Obs) : Integrable (fun p => u (Ym p) * v (Y0 p)) μ :=
    (memLp_two_obs_comp (μ := μ) u (measurable_fst.comp measurable_fst)).integrable_mul
      (memLp_two_obs_comp (μ := μ) v (measurable_snd.comp measurable_fst))
  have hpt (p : ThreeSliceConfig Slice) :
      I (Ym p) * I (Y0 p) * (f (Ym p) - f (Y0 p))^2 =
        h (Ym p) * I (Y0 p) + I (Ym p) * h (Y0 p) - 2 * (g (Ym p) * g (Y0 p)) := by
    change _ = (I (Ym p) * f (Ym p)^2) * I (Y0 p) +
      I (Ym p) * (I (Y0 p) * f (Y0 p)^2) - 2 * ((I (Ym p) * f (Ym p)) * (I (Y0 p) * f (Y0 p)))
    ring
  change (1 / 2 : ℝ) * (∫ p, I (Ym p) * I (Y0 p) * (f (Ym p) - f (Y0 p))^2 ∂μ) = _
  simp_rw [hpt]
  have hsplit := integral_sub ((hi h I).add (hi I h)) ((hi g g).const_mul 2)
  simp only [Pi.add_apply] at hsplit
  rw [hsplit, integral_add (hi h I) (hi I h), integral_const_mul,
    stationaryPairMoment_eq, stationaryPairMoment_eq, stationaryPairMoment_eq]
  change _ = (1 / 2 : ℝ) * _
  have hr (u v : Obs) : Integrable (fun U => u U * P v U) π := (u * P v).integrable _
  have hsplit' := integral_sub ((hr h I).add (hr I h)) ((hr g g).const_mul 2)
  simp only [Pi.add_apply] at hsplit'
  rw [hsplit', integral_add (hr h I) (hr I h), integral_const_mul]
  rfl

/-- On one good cell the actual even-lag pair energy controls every bounded
test centered on that cell. The prefactor charges the cell's stationary
mass and a single kinetic likelihood oscillation. -/
theorem goodPairDissip_ge_cellCentered (hβ : 0 ≤ β) (E : PrincipalEigenpair Slice β)
    (G : Set Cfg) (hG : MeasurableSet G) (m : ℕ) (hm : 0 < m) {D : ℝ}
    (hDiam : ∀ U ∈ G, ∀ V ∈ G, edgeChordSum U V ≤ D) (f : Obs)
    (hmean : ∫ U, mask G hG f U ∂(groundStateMeasure E) = 0)
    (hmass : 0 < ∫ U, indObs G hG U ∂(groundStateMeasure E)) :
    (1 / 2 : ℝ) * Real.exp (-(2 * β * D)) *
      (∫ U, indObs G hG U ∂(groundStateMeasure E)) *
      l2NormSq (groundStateMeasure E) (mask G hG f) ≤ goodPairDissip E (2*m) G hG f := by
  let π := groundStateMeasure E
  let I := indObs G hG
  let g := I * f
  let h := I * f.pow 2
  change (∫ U, g U ∂π) = 0 at hmean
  let k := 2*m
  let P := (doobMarkovOp E)^[k]
  let d := Real.exp (-(2 * β * D))
  let p := ∫ U, I U ∂π
  let A := ∫ U, I U * P I U ∂π
  let B := ∫ U, I U * P h U ∂π
  let C := ∫ U, I U * P g U ∂π
  let F (x y : Cfg) := f x ^ 2 * P I y + P h y - 2 * f x * P g y
  have hd : 0 ≤ d := (Real.exp_pos _).le
  have hp : 0 < p := hmass
  have hI (x : Cfg) : 0 ≤ I x := by
    by_cases hx : x ∈ G <;> simp [I, indObs_apply, hx]
  have hGsq (x : Cfg) : (g x)^2 = h x := by
    change (I x * f x)^2 = I x * f x^2
    by_cases hx : x ∈ G <;> simp [I, indObs_apply, hx]
  have hIeq : I = indicatorObs G hG := rfl
  have hIndicator (f₀ : Cfg → ℝ) : (fun U => I U * f₀ U) = G.indicator f₀ := by
    funext U
    by_cases hU : U ∈ G <;> simp [I, indObs_apply, hU]
  have hpEq : p = π.real G := by
    change ∫ U, I U ∂π = _
    have hPt : (fun U => I U) = fun U => I U * (1 : ℝ) := by simp
    rw [hPt, hIndicator, integral_indicator hG, setIntegral_const, smul_eq_mul, mul_one]
  have hA : p^2 ≤ A := by
    rw [hpEq]
    have hRect : A = rectangleFlow E k G G hG := by
      change (∫ U, I U * P I U ∂π) = _
      rw [hIndicator, integral_indicator hG]
      simp only [rectangleFlow, hIeq]
      rfl
    rw [hRect]
    exact sq_real_measure_le_rectangleFlow E m G hG
  have hB : 0 ≤ B := by
    apply integral_nonneg
    intro U
    refine mul_nonneg (hI U) (?_ : 0 ≤ P h U)
    exact doobMarkovOp_iterate_nonneg E k (fun V => mul_nonneg (hI V) (sq_nonneg _)) U
  have hFcomp (x y : Cfg) :
      F x y = P ((f x)^2 • I + h - (2 * f x) • g) y := by
    dsimp only [P, F]
    rw [doobMarkovOp_iterate_sub, doobMarkovOp_iterate_add,
      doobMarkovOp_iterate_smul, doobMarkovOp_iterate_smul]
    rfl
  have hFunc (x : Cfg) : ∀ y, 0 ≤ (((f x)^2 • I + h - (2*f x) • g : Obs) y) := by
    intro y
    change 0 ≤ (f x)^2 * I y + I y * (f y)^2 - (2*f x) * (I y * f y)
    calc 0 ≤ I y * (f x - f y)^2 := mul_nonneg (hI y) (sq_nonneg _)
      _ = _ := by ring
  have hcomp (x y : Cfg) (hx : x ∈ G) (hy : y ∈ G) : d * F x y ≤ F x x := by
    rw [hFcomp, hFcomp]
    have hk : 0 < k := Nat.mul_pos (by decide : 0 < 2) hm
    have he := doobIterate_le_of_start_chord hβ E hk
      ((f x)^2 • I + h - (2*f x) • g) (hFunc x) y x
    have hP0 : 0 ≤ P ((f x)^2 • I + h - (2*f x) • g) x :=
      doobMarkovOp_iterate_nonneg E k (hFunc x) x
    have hScale : 0 ≤ 2 * β := by positivity
    have hCost := mul_le_mul_of_nonneg_left (hDiam x hx y hy) hScale
    have hCost' : Real.exp (2 * β * edgeChordSum x y) ≤ Real.exp (2 * β * D) :=
      Real.exp_le_exp.mpr hCost
    have hBound := he.trans (mul_le_mul_of_nonneg_right hCost' hP0)
    have h := mul_le_mul_of_nonneg_left hBound hd
    have hCancel : d * Real.exp (2 * β * D) = 1 := by simp [d, Real.exp_neg]
    rwa [← mul_assoc, hCancel, one_mul] at h
  have hi (u v : Obs) : Integrable (fun U => u U * P v U) π := (u * P v).integrable _
  have hiF (x : Cfg) : Integrable (fun y => I y * F x y) π := by
    have hz : (fun y => I y * F x y) =
        fun y => (f x)^2 * (I y * P I y) + I y * P h y - (2 * f x) * (I y * P g y) := by
      funext y
      dsimp only [F]
      ring
    rw [hz]
    exact (((hi I I).const_mul _).add (hi I h)).sub ((hi I g).const_mul _)
  have hIntF (x : Cfg) :
      ∫ y, I y * F x y ∂π = f x ^ 2 * A + B - 2 * f x * C := by
    have hz : (fun y => I y * F x y) =
        fun y => (f x)^2 * (I y * P I y) + I y * P h y - (2 * f x) * (I y * P g y) := by
      funext y
      dsimp only [F]
      ring
    rw [hz]
    have hsub := integral_sub (((hi I I).const_mul ((f x)^2)).add (hi I h))
      ((hi I g).const_mul (2*f x))
    simp only [Pi.add_apply] at hsub
    rw [hsub, integral_add ((hi I I).const_mul _) (hi I h), integral_const_mul, integral_const_mul]
  have hpoint (x : Cfg) : d * (h x * A + I x * B - 2 * (g x * C)) ≤ p * (I x * F x x) := by
    by_cases hx : x ∈ G
    · have hIx : I x = 1 := by simp [I, indObs_apply, hx]
      have hh := integral_mono ((hiF x).const_mul d) (I.integrable π |>.mul_const (F x x))
          (fun y => ?_)
      · rw [integral_const_mul, hIntF, integral_mul_const] at hh
        change d * ((I x * (f x)^2) * A + I x * B - 2 * ((I x * f x) * C)) ≤ _
        rw [hIx, one_mul, one_mul, one_mul, one_mul]
        dsimp only [p]
        linarith
      · change d * (I y * F x y) ≤ I y * F x x
        rw [mul_left_comm]
        by_cases hy : y ∈ G
        · exact mul_le_mul_of_nonneg_left (hcomp x y hx hy) (hI y)
        · have hIy : I y = 0 := by simp [I, indObs_apply, hy]
          rw [hIy, zero_mul, zero_mul]
    · have hIx : I x = 0 := by simp [I, indObs_apply, hx]
      change d * ((I x * (f x)^2) * A + I x * B - 2 * ((I x * f x) * C)) ≤ _
      simp [hIx]
  have hfDiag : (fun x => I x * F x x) =
      fun x => h x * P I x + I x * P h x - 2 * (g x * P g x) := by
    funext x
    change I x * (f x ^ 2 * P I x + P h x - 2 * f x * P g x) =
      I x * f x^2 * P I x + I x * P h x - 2 * (I x * f x * P g x)
    ring
  have hiDiag : Integrable (fun x => I x * F x x) π := by
    rw [hfDiag]
    exact ((hi h I).add (hi I h)).sub ((hi g g).const_mul 2)
  have hintL : Integrable (fun x => h x * A + I x * B - 2 * (g x * C)) π :=
    (((h.integrable π).mul_const A).add ((I.integrable π).mul_const B)).sub
      (((g.integrable π).mul_const C).const_mul 2)
  have hInt := integral_mono (hintL.const_mul d) (hiDiag.const_mul p) hpoint
  rw [integral_const_mul, integral_const_mul, hfDiag] at hInt
  have hl := integral_sub (((h.integrable π).mul_const A).add ((I.integrable π).mul_const B))
    (((g.integrable π).mul_const C).const_mul 2)
  simp only [Pi.add_apply] at hl
  rw [hl, integral_add ((h.integrable π).mul_const A) ((I.integrable π).mul_const B),
    integral_mul_const, integral_mul_const, integral_const_mul, integral_mul_const, hmean, zero_mul,
    mul_zero, sub_zero] at hInt
  have hn : ∫ x, h x ∂π = l2NormSq π g := by
    unfold l2NormSq
    simp_rw [hGsq]
  rw [hn] at hInt
  have hGood := goodPairDissip_eq_polynomial E k G hG f
  change goodPairDissip E k G hG f = (1 / 2 : ℝ) *
    ∫ U, (h U * P I U + I U * P h U - 2 * (g U * P g U)) ∂π at hGood
  have hn0 := l2NormSq_nonneg π g
  have hLower : d * (p^2 * l2NormSq π g) ≤ p * (2 * goodPairDissip E k G hG f) := by
    calc
      _ ≤ d * (l2NormSq π g * A + p * B) := by
        apply mul_le_mul_of_nonneg_left _ hd
        linarith only [mul_le_mul_of_nonneg_right hA hn0, mul_nonneg hp.le hB]
      _ ≤ _ := by
        rw [hGood]
        linarith
  change (1/2 : ℝ) * d * p * l2NormSq π g ≤ _
  apply (le_of_mul_le_mul_left _ hp)
  nlinarith only [hLower]


/-- The even lag (2lceil s/(2a)
ceil) has physical duration in
([s,s+2a)). For a cell of chord diameter (kappa/eta), the kinetic
coefficient is independent of lattice spacing and bare coupling. -/
theorem goodPairDissip_ge_physicalLag_cellCentered (hβ : 0 < β)
    (E : PrincipalEigenpair Slice β) (G : Set Cfg) (hG : MeasurableSet G)
    {a s κ : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hDiam : ∀ U ∈ G, ∀ V ∈ G, edgeChordSum U V ≤ κ / β) (f : Obs)
    (hmean : ∫ U, mask G hG f U ∂(groundStateMeasure E) = 0)
    (hmass : 0 < ∫ U, indObs G hG U ∂(groundStateMeasure E)) :
    let k := 2 * ⌈s / (2*a)⌉₊
    s ≤ (k : ℝ)*a ∧ (k : ℝ)*a < s + 2*a ∧
      (1 / 2 : ℝ) * Real.exp (-(2 * κ)) *
        (∫ U, indObs G hG U ∂(groundStateMeasure E)) *
        l2NormSq (groundStateMeasure E) (mask G hG f) ≤ goodPairDissip E k G hG f := by
  intro k
  have ha2 : 0 < 2*a := by positivity
  have hMs := Nat.le_ceil (s / (2*a))
  have hMu := Nat.ceil_lt_add_one (div_nonneg hs.le ha2.le)
  have hl := (div_le_iff₀ ha2).mp hMs
  have hu' := mul_lt_mul_of_pos_right hMu ha2
  rw [add_mul, div_mul_cancel₀ _ ha2.ne', one_mul] at hu'
  have hmul : (k : ℝ)*a = (⌈s / (2*a)⌉₊ : ℝ) * (2*a) := by
    dsimp only [k]
    push_cast
    ring
  have hScale : 2 * β * (κ / β) = 2 * κ := by field_simp
  refine ⟨by rw [hmul]; exact hl, by rw [hmul]; linarith only [hu'], ?_⟩
  simpa only [k, hScale] using
    goodPairDissip_ge_cellCentered hβ.le E G hG ⌈s / (2*a)⌉₊
      (Nat.ceil_pos.mpr (div_pos hs ha2)) hDiam f hmean hmass

/-- Every inverse-coupling cap of a flat toron contains a nonzero
cell-centered transverse test, with a lower Wilson pair energy at the
physical lag. The norm and the mass use the same conditioned set. -/
theorem toronCap_exists_positive_goodPairDissip
    (E : PrincipalEigenpair Slice β) {κ a s : ℝ} (hβ : 0 < β) (hκ : 0 < κ)
    (ha : 0 < a) (hs : 0 < s) (n : ℕ) {α : ℝ} (hα : α ∈ Set.Icc 0 1)
    (φ : Fin 3 → ℝ) :
    let W := flatConst (L := L) (abelianToron L φ)
    let G := {U | edgeChordSum U W < κ / (2 * β)}
    ∃ (hG : MeasurableSet G) (δ : ℝ) (c : ℝ), δ > 0 ∧
      let f := compObs (zeroModeCoordFull L n α) (transverseBandInd δ) -
        c • (1 : Obs)
      let π := groundStateMeasure E
      let k := 2 * ⌈s / (2*a)⌉₊
      0 < l2NormSq π (mask G hG f) ∧
        (∫ U, mask G hG f U ∂π) = 0 ∧
        (1 / 2 : ℝ) * Real.exp (-(2 * κ)) * (π G).toReal *
          l2NormSq π (mask G hG f) ≤ goodPairDissip E k G hG f := by
  intro W G
  let π := groundStateMeasure E
  have hGopen : IsOpen G := by
    have hPair : Continuous (fun U : Cfg => (U, W)) := continuous_id.prodMk continuous_const
    have hChord := (continuous_edgeChordSum (S := Slice)).comp hPair
    simpa only [Function.comp_def] using isOpen_lt hChord (continuous_const (y := κ/(2*β)))
  let hG := hGopen.measurableSet
  have hp : 0 < (π G).toReal := by
    have hW : W ∈ G := by
      change edgeChordSum W W < κ / (2 * β)
      rw [edgeChordSum_self]
      positivity
    have h := groundStateMeasure_open_pos E hGopen ⟨W,hW⟩
    exact ENNReal.toReal_pos h.ne' (measure_ne_top _ _)
  obtain ⟨δ, hδ, hvar, _⟩ := toronCap_transverseBand_positive_variance_compare hβ hκ E n hα φ
  let u := compObs (zeroModeCoordFull L n α) (transverseBandInd δ)
  let ν := condProbMeasure π G
  let c := ∫ U, u U ∂ν
  let f := u - c • (1 : Obs)
  have hVar : 0 < ∫ U, (f U)^2 ∂ν := by
    change 0 < ∫ U, (u U - c * 1)^2 ∂ν
    simp only [mul_one]
    exact hvar
  have hcent : ∫ U, f U ∂ν = 0 := by
    letI := isProbabilityMeasure_condProbMeasure π hp
    change ∫ U, u U - c * 1 ∂ν = 0
    simp only [mul_one]
    rw [integral_sub (u.integrable _) (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_self _
  rw [integral_condProbMeasure] at hVar hcent
  have hMean : ∫ U, mask G hG f U ∂π = 0 := by
    change ∫ U, indObs G hG U * f U ∂π = 0
    have heq (U : Cfg) : indObs G hG U * f U = G.indicator f U := by
      by_cases hU : U ∈ G <;> simp [indObs_apply, hU]
    simp_rw [heq]
    rw [integral_indicator hG]
    exact (mul_eq_zero.mp hcent).resolve_left (inv_ne_zero hp.ne')
  have hNorm : 0 < l2NormSq π (mask G hG f) := by
    rw [mask_normSq]
    exact pos_of_mul_pos_right hVar (inv_nonneg.mpr hp.le)
  have hMass : ∫ U, indObs G hG U ∂π = (π G).toReal := by
    simp_rw [indObs_apply]
    rw [integral_indicator hG, integral_const]
    simp [Measure.real_def]
  have hDiam (U : Cfg) (hU : U ∈ G) (V : Cfg) (hV : V ∈ G) :
      edgeChordSum U V ≤ κ / β := by
    have h := edgeChordSum_le_via U V W
    change edgeChordSum U W < κ / (2 * β) at hU
    change edgeChordSum V W < κ / (2 * β) at hV
    have htwo : κ / (2*β) + κ / (2*β) = κ / β := by field_simp; norm_num
    linarith
  have hC := (goodPairDissip_ge_physicalLag_cellCentered hβ E G hG ha hs
    hDiam f hMean (by rw [hMass]; exact hp)).2.2
  rw [hMass] at hC
  exact ⟨hG, δ, c, hδ, hNorm, hMean, hC⟩

/-- The contribution of one ordered endpoint rectangle to the physical-lag pair energy. -/
def cellPairDissip (E : PrincipalEigenpair Slice β) (k : ℕ)
    (A B : Set Cfg) (hA : MeasurableSet A) (hB : MeasurableSet B) (f : Obs) : ℝ :=
  (1 / 2 : ℝ) * ∫ p, indObs A hA (Ym p) * indObs B hB (Y0 p) *
    (f (Ym p) - f (Y0 p))^2 ∂kStepThreeSliceLaw E k

/-- The ground-state mean on one measurable cell. -/
def cellMean (E : PrincipalEigenpair Slice β) (A : Set Cfg) (f : Obs) : ℝ :=
  (∫ U in A, f U ∂groundStateMeasure E) / (groundStateMeasure E).real A

/-- The ground-state variance on one measurable cell. -/
def cellVariance (E : PrincipalEigenpair Slice β) (A : Set Cfg) (f : Obs) : ℝ :=
  (∫ U in A, (f U - cellMean E A f)^2 ∂groundStateMeasure E) /
    (groundStateMeasure E).real A

private theorem sum_indObs_eq_iUnion {ι : Type*} [Fintype ι]
    (G : ι → Set Cfg) (hG : ∀ i, MeasurableSet (G i))
    (hdis : Pairwise (fun i j => Disjoint (G i) (G j))) (x : Cfg) :
    (∑ i, indObs (G i) (hG i) x) =
      indObs (⋃ i, G i) (MeasurableSet.iUnion hG) x := by
  classical
  by_cases hx : x ∈ ⋃ i, G i
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    rw [Finset.sum_eq_single i]
    · simp [indObs_apply, hx, hi]
    · intro j _ hj
      have hnot : x ∉ G j := fun h => Set.disjoint_left.mp (hdis hj) h hi
      simp [indObs_apply, hnot]
    · simp
  · have hnot (i : ι) : x ∉ G i := fun h => hx (Set.mem_iUnion.mpr ⟨i, h⟩)
    simp [indObs_apply, hnot, hx]

/-- The surviving good-pair energy is the sum over ordered cell rectangles.
The decomposition uses the original stationary pair law and keeps off-diagonal cells. -/
theorem goodPairDissip_iUnion_eq_sum_cellPairDissip {ι : Type*} [Fintype ι]
    (E : PrincipalEigenpair Slice β) (k : ℕ)
    (G : ι → Set Cfg) (hG : ∀ i, MeasurableSet (G i))
    (hdis : Pairwise (fun i j => Disjoint (G i) (G j))) (f : Obs) :
    goodPairDissip E k (⋃ i, G i) (MeasurableSet.iUnion hG) f =
      ∑ i, ∑ j, cellPairDissip E k (G i) (G j) (hG i) (hG j) f := by
  classical
  let μ := kStepThreeSliceLaw E k
  let pull (g : Obs) (p : ThreeSliceConfig Slice → Cfg) (hp : Measurable p) :
      BoundedMeasurableObs (ThreeSliceConfig Slice) :=
    ⟨fun x => g (p x), g.measurable.comp hp,
      by obtain ⟨M, hM⟩ := g.bounded'; exact ⟨M, fun x => hM (p x)⟩⟩
  let hm : Measurable (Ym : ThreeSliceConfig Slice → Cfg) := measurable_fst.comp measurable_fst
  let h0 : Measurable (Y0 : ThreeSliceConfig Slice → Cfg) := measurable_snd.comp measurable_fst
  let q (i j : ι) : ThreeSliceConfig Slice → ℝ :=
    fun p => indObs (G i) (hG i) (Ym p) * indObs (G j) (hG j) (Y0 p) *
      (f (Ym p) - f (Y0 p))^2
  have hint (i j : ι) : Integrable (q i j) μ := by
    exact ((pull (indObs (G i) (hG i)) Ym hm * pull (indObs (G j) (hG j)) Y0 h0) *
      (pull f Ym hm - pull f Y0 h0).pow 2).integrable μ
  have hpoint (p : ThreeSliceConfig Slice) :
      indObs (⋃ i, G i) (MeasurableSet.iUnion hG) (Ym p) *
          indObs (⋃ i, G i) (MeasurableSet.iUnion hG) (Y0 p) *
          (f (Ym p) - f (Y0 p))^2 = ∑ i, ∑ j, q i j p := by
    rw [← sum_indObs_eq_iUnion G hG hdis (Ym p), ← sum_indObs_eq_iUnion G hG hdis (Y0 p),
      Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.sum_mul]
  unfold goodPairDissip cellPairDissip
  simp_rw [hpoint]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hint _ j), Finset.mul_sum]
  rfl

/-- Rectangle lower comparisons control within-cell variance weighted by outgoing
and incoming comparison mass, plus the graph energy of the cell means. -/
theorem goodPairDissip_iUnion_ge_weighted_cellVariance {ι : Type*} [Fintype ι]
    (E : PrincipalEigenpair Slice β) (k : ℕ)
    (G : ι → Set Cfg) (hG : ∀ i, MeasurableSet (G i))
    (hdis : Pairwise (fun i j => Disjoint (G i) (G j))) (f : Obs) (w : ι → ι → ℝ)
    (hw : ∀ i j, w i j * (cellVariance E (G i) f + cellVariance E (G j) f +
      (cellMean E (G i) f - cellMean E (G j) f)^2) ≤
      cellPairDissip E k (G i) (G j) (hG i) (hG j) f) :
    (∑ i, ((∑ j, w i j) + (∑ j, w j i)) * cellVariance E (G i) f) +
      (∑ i, ∑ j, w i j * (cellMean E (G i) f - cellMean E (G j) f)^2) ≤
      goodPairDissip E k (⋃ i, G i) (MeasurableSet.iUnion hG) f := by
  classical
  rw [goodPairDissip_iUnion_eq_sum_cellPairDissip E k G hG hdis f]
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hw i j))
  simp only [mul_add, Finset.sum_add_distrib] at h
  have hswap :
      (∑ i, ∑ j, w i j * cellVariance E (G j) f) =
        ∑ i, ∑ j, w j i * cellVariance E (G i) f := Finset.sum_comm
  rw [hswap] at h
  simpa only [add_mul, Finset.sum_add_distrib, Finset.sum_mul] using h

private theorem cellVariance_eq_secondMoment (E : PrincipalEigenpair Slice β)
    (A : Set Cfg) (f : Obs) (hA : 0 < (groundStateMeasure E).real A) :
    cellVariance E A f =
      (∫ U in A, (f U)^2 ∂groundStateMeasure E) / (groundStateMeasure E).real A -
        (cellMean E A f)^2 := by
  let π := groundStateMeasure E
  let m := cellMean E A f
  have hi : Integrable f (π.restrict A) := f.integrable _
  have hq : Integrable (fun U => (f U)^2) (π.restrict A) := (f.pow 2).integrable _
  have ht := integral_add (hq.sub (hi.const_mul (2 * m)))
    (integrable_const (m^2) (μ := π.restrict A))
  simp only [Pi.sub_apply] at ht
  have hpt (U : Cfg) : (f U - m)^2 = (f U)^2 - (2 * m) * f U + m^2 := by ring
  unfold cellVariance
  change (∫ U in A, (f U - m)^2 ∂π) / π.real A = _ - m^2
  simp_rw [hpt]
  rw [ht, integral_sub hq (hi.const_mul (2 * m)), integral_const_mul, setIntegral_const, smul_eq_mul]
  dsimp only [m, cellMean]
  change ((∫ U in A, (f U)^2 ∂π) -
    2 * ((∫ U in A, f U ∂π) / π.real A) * (∫ U in A, f U ∂π) +
    π.real A * ((∫ U in A, f U ∂π) / π.real A)^2) / π.real A =
    (∫ U in A, (f U)^2 ∂π) / π.real A - ((∫ U in A, f U ∂π) / π.real A)^2
  have hA' : π.real A ≠ 0 := ne_of_gt hA
  field_simp [hA']
  ring

/-- The stationary mass of the good region is the sum of the masses of its cells. -/
theorem goodMass_iUnion_eq_sum {ι : Type*} [Fintype ι]
    (E : PrincipalEigenpair Slice β) (A : ι → Set Cfg)
    (hA : ∀ i, MeasurableSet (A i)) (hdis : Pairwise (fun i j => Disjoint (A i) (A j))) :
    (groundStateMeasure E).real (⋃ i, A i) = ∑ i, (groundStateMeasure E).real (A i) := by
  simpa only [setIntegral_const, smul_eq_mul, mul_one] using
    (integral_iUnion_fintype (μ := groundStateMeasure E) (f := fun _ => (1 : ℝ))
      hA hdis (fun _ => (integrable_const _).integrableOn))

/-- The conditional mean in the good region is the mass-weighted mean of the
conditional means of its cells. -/
theorem cellMean_iUnion_eq {ι : Type*} [Fintype ι]
    (E : PrincipalEigenpair Slice β) (A : ι → Set Cfg)
    (hA : ∀ i, MeasurableSet (A i)) (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hp : ∀ i, 0 < (groundStateMeasure E).real (A i)) (f : Obs) :
    cellMean E (⋃ i, A i) f =
      (∑ i, (groundStateMeasure E).real (A i) * cellMean E (A i) f) /
        (groundStateMeasure E).real (⋃ i, A i) := by
  unfold cellMean
  rw [integral_iUnion_fintype hA hdis (fun _ => (f.integrable _).integrableOn)]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (mul_div_cancel₀ _ (hp i).ne').symm

#print axioms goodMass_iUnion_eq_sum
#print axioms cellMean_iUnion_eq

/-- The good-region variance splits into within-cell variance and the variance
of the cell means. Each term uses its mass in the original stationary law. -/
theorem goodMass_mul_cellVariance_iUnion_eq {ι : Type*} [Fintype ι]
    (E : PrincipalEigenpair Slice β) (A : ι → Set Cfg)
    (hA : ∀ i, MeasurableSet (A i)) (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hp : ∀ i, 0 < (groundStateMeasure E).real (A i))
    (hG : 0 < (groundStateMeasure E).real (⋃ i, A i)) (f : Obs) :
    let π := groundStateMeasure E
    let G := ⋃ i, A i
    π.real G * cellVariance E G f =
      (∑ i, π.real (A i) * cellVariance E (A i) f) +
        ∑ i, π.real (A i) * (cellMean E (A i) f - cellMean E G f)^2 := by
  intro π G
  let m := cellMean E G f
  let z : Obs := (f - m • (1 : Obs)).pow 2
  have hz (U : Cfg) : z U = (f U - m)^2 := by
    change (f U - m * 1)^2 = _
    rw [mul_one]
  have hsplit : (∫ U in G, (f U - m)^2 ∂π) =
      ∑ i, ∫ U in A i, (f U - m)^2 ∂π := by
    simp_rw [← hz]
    exact integral_iUnion_fintype hA hdis (fun _ => (z.integrable π).integrableOn)
  have hcell (i : ι) : (∫ U in A i, (f U - m)^2 ∂π) =
      π.real (A i) * cellVariance E (A i) f +
        π.real (A i) * (cellMean E (A i) f - m)^2 := by
    let p := π.real (A i)
    let c := cellMean E (A i) f
    let J := ∫ U in A i, f U ∂π
    let Q := ∫ U in A i, (f U)^2 ∂π
    have hp' : p ≠ 0 := (hp i).ne'
    have hc : p * c = J := by
      change p * (J / p) = J
      field_simp [hp']
    have hv : p * cellVariance E (A i) f = Q - p * c^2 := by
      rw [cellVariance_eq_secondMoment E (A i) f (hp i)]
      change p * (Q / p - c^2) = _
      field_simp [hp']
    have hi : Integrable f (π.restrict (A i)) := f.integrable _
    have hq : Integrable (fun U => (f U)^2) (π.restrict (A i)) := (f.pow 2).integrable _
    have hsum := integral_add (hq.sub (hi.const_mul (2 * m)))
      (integrable_const (m^2) (μ := π.restrict (A i)))
    simp only [Pi.sub_apply] at hsum
    have hpt (U : Cfg) : (f U - m)^2 = (f U)^2 - (2 * m) * f U + m^2 := by ring
    simp_rw [hpt]
    rw [hsum, integral_sub hq (hi.const_mul (2 * m)), integral_const_mul, setIntegral_const, smul_eq_mul]
    change Q - 2 * m * J + p * m^2 = p * cellVariance E (A i) f + p * (c - m)^2
    rw [hv, ← hc]
    ring
  have hG' : π.real G ≠ 0 := hG.ne'
  change π.real G * ((∫ U in G, (f U - m)^2 ∂π) / π.real G) =
    (∑ i, π.real (A i) * cellVariance E (A i) f) +
      ∑ i, π.real (A i) * (cellMean E (A i) f - m)^2
  rw [mul_div_cancel₀ _ hG', hsplit]
  simp_rw [hcell]
  rw [Finset.sum_add_distrib]

#print axioms goodMass_mul_cellVariance_iUnion_eq

/-- Centering on the whole stationary slice controls the conditional mean on the
surviving region through the original test's bad-set squared mass. -/
theorem goodMass_mul_cellVariance_ge_of_centered
    (E : PrincipalEigenpair Slice β) {G : Set Cfg} (hG : MeasurableSet G)
    (hp : 0 < (groundStateMeasure E).real G) (f : Obs)
    (hf : (∫ U, f U ∂groundStateMeasure E) = 0) :
    l2NormSq (groundStateMeasure E) (mask G hG f) -
        ((groundStateMeasure E).real Gᶜ / (groundStateMeasure E).real G) *
          l2NormSq (groundStateMeasure E) (mask Gᶜ hG.compl f) ≤
      (groundStateMeasure E).real G * cellVariance E G f := by
  let π := groundStateMeasure E
  let b := indObs Gᶜ hG.compl
  have hJ : l2NormSq π b = π.real Gᶜ := by
    calc
      l2NormSq π b = ∫ U, Gᶜ.indicator (fun _ => (1 : ℝ)) U ∂π := by
        apply integral_congr_ae (Eventually.of_forall fun U => ?_)
        change (indObs Gᶜ hG.compl U)^2 = Gᶜ.indicator (fun _ => (1 : ℝ)) U
        by_cases hu : U ∈ G <;> simp [indObs_apply, hu]
      _ = ∫ _ in Gᶜ, (1 : ℝ) ∂π := integral_indicator hG.compl
      _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_one]
  have hI : l2Inner π (mask Gᶜ hG.compl f) b = ∫ U in Gᶜ, f U ∂π := by
    unfold l2Inner
    rw [← integral_indicator hG.compl]
    apply integral_congr_ae (Eventually.of_forall fun U => ?_)
    change (indObs Gᶜ hG.compl U * f U) * indObs Gᶜ hG.compl U =
      Gᶜ.indicator (fun U => f U) U
    by_cases hu : U ∈ G <;> simp [indObs_apply, hu]
  have hcenter := integral_add_compl hG (f.integrable π)
  rw [hf] at hcenter
  change (∫ U in G, f U ∂π) + (∫ U in Gᶜ, f U ∂π) = 0 at hcenter
  have hsign : (∫ U in G, f U ∂π) = -(∫ U in Gᶜ, f U ∂π) := by linarith
  have hcs := l2Inner_sq_le_l2NormSq_mul π (mask Gᶜ hG.compl f) b
  rw [hI, hJ] at hcs
  have hmean : π.real G * (cellMean E G f)^2 ≤
      (π.real Gᶜ / π.real G) * l2NormSq π (mask Gᶜ hG.compl f) := by
    unfold cellMean
    change π.real G * (((∫ U in G, f U ∂π) / π.real G)^2) ≤ _
    rw [hsign]
    have hp' : 0 < π.real G := hp
    apply (mul_le_mul_iff_right₀ hp').mp
    field_simp [hp'.ne']
    nlinarith only [hcs]
  rw [cellVariance_eq_secondMoment E G f hp, mask_normSq]
  have hπ : π.real G ≠ 0 := hp.ne'
  calc
    _ ≤ (∫ U in G, f U ^ 2 ∂π) - π.real G * (cellMean E G f)^2 :=
      sub_le_sub_left hmean _
    _ = _ := by field_simp [hπ]; ring

/-- The independent product reference for a rectangle retains both local
variances and the squared difference of the two cell means. -/
theorem integral_cellProduct_sq_diff (E : PrincipalEigenpair Slice β) (A B : Set Cfg)
    (f : Obs) (hA : 0 < (groundStateMeasure E).real A)
    (hB : 0 < (groundStateMeasure E).real B) :
    let π := groundStateMeasure E
    (∫ p : Cfg × Cfg, (f p.1 - f p.2)^2 ∂((π.restrict A).prod (π.restrict B))) =
      (π.real A * π.real B) *
        (cellVariance E A f + cellVariance E B f + (cellMean E A f - cellMean E B f)^2) := by
  intro π
  let μ := π.restrict A
  let ν := π.restrict B
  let f₁ : Cfg × Cfg → ℝ := fun p => (f p.1)^2 * 1
  let f₂ : Cfg × Cfg → ℝ := fun p => 1 * (f p.2)^2
  let f₃ : Cfg × Cfg → ℝ := fun p => f p.1 * f p.2
  have h₁ : Integrable f₁ (μ.prod ν) :=
    ((f.pow 2).integrable μ).mul_prod (integrable_const 1)
  have h₂ : Integrable f₂ (μ.prod ν) :=
    (integrable_const 1).mul_prod ((f.pow 2).integrable ν)
  have h₃ : Integrable f₃ (μ.prod ν) :=
    (f.integrable μ).mul_prod (f.integrable ν)
  have hpt (p : Cfg × Cfg) : (f p.1 - f p.2)^2 = f₁ p + f₂ p - 2 * f₃ p := by
    simp only [f₁, f₂, f₃, mul_one, one_mul]
    ring
  change (∫ p, (f p.1 - f p.2)^2 ∂(μ.prod ν)) = _
  simp_rw [hpt]
  have hSplit := integral_sub (h₁.add h₂) (h₃.const_mul 2)
  simp only [Pi.add_apply] at hSplit
  rw [hSplit, integral_add h₁ h₂, integral_const_mul (2 : ℝ) f₃]
  dsimp only [f₁, f₂, f₃]
  rw [integral_prod_mul (fun U : Cfg => (f U)^2) (fun _ : Cfg => (1 : ℝ)),
    integral_prod_mul (fun _ : Cfg => (1 : ℝ)) (fun U : Cfg => (f U)^2),
    integral_prod_mul (f : Cfg → ℝ) (f : Cfg → ℝ),
    cellVariance_eq_secondMoment E A f hA, cellVariance_eq_secondMoment E B f hB]
  simp only [μ, ν, setIntegral_const, smul_eq_mul, mul_one, cellMean]
  change _ = (π.real A * π.real B) * (_ / π.real A - (_ / π.real A)^2 +
    (_ / π.real B - (_ / π.real B)^2) + (_ / π.real A - _ / π.real B)^2)
  change 0 < π.real A at hA
  change 0 < π.real B at hB
  field_simp
  ring

#print axioms integral_cellProduct_sq_diff

private theorem sum_obs_apply {ι : Type*} (s : Finset ι) (g : ι → Obs) (x : Cfg) :
    (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    change g i x + (∑ j ∈ s, g j) x = _
    rw [ih]

/-- The mass of a row returning to the good region adds over the target cells. -/
theorem rectangleFlow_iUnion_target_eq_sum {ι : Type*} [Fintype ι]
    (E : PrincipalEigenpair Slice β) (k : ℕ) (A : Set Cfg)
    (G : ι → Set Cfg) (hG : ∀ i, MeasurableSet (G i))
    (hdis : Pairwise (fun i j => Disjoint (G i) (G j))) :
    rectangleFlow E k A (⋃ i, G i) (MeasurableSet.iUnion hG) =
      ∑ j, rectangleFlow E k A (G j) (hG j) := by
  classical
  have hsum : (∑ j, indicatorObs (G j) (hG j)) =
      indicatorObs (⋃ i, G i) (MeasurableSet.iUnion hG) := by
    ext x
    rw [sum_obs_apply]
    change (∑ j, indObs (G j) (hG j) x) =
      indObs (⋃ i, G i) (MeasurableSet.iUnion hG) x
    exact sum_indObs_eq_iUnion G hG hdis x
  unfold rectangleFlow
  rw [← hsum, SU2LowEnergyMultiscaleCoercivity.doobMarkovOp_iterate_sum]
  simp_rw [sum_obs_apply]
  rw [integral_finsetSum _ (fun j _ =>
    (((doobMarkovOp E)^[k] (indicatorObs (G j) (hG j)))).integrable _)]

/-- An ordered good-cell pair controls the two conditioned variances and the
difference of the cell means with a coefficient from the actual rectangle flow. -/
theorem cellPairDissip_ge_cellVariance_add_meanDiff (hβ : 0 ≤ β)
    (E : PrincipalEigenpair Slice β) {k : ℕ} (hk : 0 < k)
    {A B : Set Cfg} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {D D' : ℝ} (hD : ∀ U ∈ A, ∀ V ∈ A, edgeChordSum U V ≤ D)
    (hD' : ∀ U ∈ B, ∀ V ∈ B, edgeChordSum U V ≤ D')
    (hπA : 0 < (groundStateMeasure E).real A) (hπB : 0 < (groundStateMeasure E).real B)
    (f : Obs) :
    (1 / 2 : ℝ) * Real.exp (-(2 * β * (D + D'))) * rectangleFlow E k A B hB *
      (cellVariance E A f + cellVariance E B f + (cellMean E A f - cellMean E B f)^2) ≤
      cellPairDissip E k A B hA hB f := by
  let π := groundStateMeasure E
  let μ := stationaryPairLaw E k
  let F : Cfg × Cfg → ℝ := fun p => (f p.1 - f p.2)^2
  let c := Real.exp (-(2 * β * (D + D'))) * rectangleFlow E k A B hB /
    (π.real A * π.real B)
  have hnon : 0 ≤ c := by
    have hf : 0 ≤ rectangleFlow E k A B hB := by
      rw [← stationaryPairLaw_real_prod E k hA hB]
      exact ENNReal.toReal_nonneg
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le hf) (mul_nonneg hπA.le hπB.le)
  have hm : Measurable F :=
    ((f.measurable.comp measurable_fst).sub (f.measurable.comp measurable_snd)).pow_const 2
  have hi : Integrable F μ := by
    obtain ⟨C, hC, hF⟩ := f.nonneg_bound
    refine Integrable.of_bound hm.aestronglyMeasurable ((2 * C)^2)
      (Filter.Eventually.of_forall fun p => ?_)
    have ha : |f p.1 - f p.2| ≤ 2 * C :=
      (abs_sub _ _).trans (by linarith [hF p.1, hF p.2])
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr (by simpa only [abs_of_nonneg (show 0 ≤ 2 * C by positivity)] using ha)
  have hDom : ENNReal.ofReal c • ((π.restrict A).prod (π.restrict B)) ≤ μ.restrict (A ×ˢ B) :=
    stationaryPairLaw_cross_cell_domination hβ E hk hA hB hD hD' hπA hπB
  have hLow := integral_mono_measure hDom
    (Filter.Eventually.of_forall (fun p : Cfg × Cfg => sq_nonneg (f p.1 - f p.2)))
    hi.integrableOn
  rw [integral_smul_measure, ENNReal.toReal_ofReal hnon, smul_eq_mul,
    integral_cellProduct_sq_diff E A B f hπA hπB] at hLow
  have hPoint (p : ThreeSliceConfig Slice) :
      (A ×ˢ B).indicator F p.1 =
        indObs A hA (Ym p) * indObs B hB (Y0 p) * (f (Ym p) - f (Y0 p))^2 := by
    change (A ×ˢ B).indicator F p.1 =
      indObs A hA p.1.1 * indObs B hB p.1.2 * F p.1
    by_cases ha : p.1.1 ∈ A <;> by_cases hb : p.1.2 ∈ B <;> simp [indObs_apply, ha, hb]
  have hEq : (∫ p in A ×ˢ B, F p ∂μ) = 2 * cellPairDissip E k A B hA hB f := by
    unfold cellPairDissip
    rw [← integral_indicator (hA.prod hB), show μ = Measure.map Prod.fst (kStepThreeSliceLaw E k)
      from stationaryPairLaw_eq_map_fst E k,
      integral_map measurable_fst.aemeasurable (hm.indicator (hA.prod hB)).aestronglyMeasurable]
    change (∫ p, (A ×ˢ B).indicator F p.1 ∂kStepThreeSliceLaw E k) = _
    simp_rw [hPoint]
    ring
  change _ ≤ ∫ p in A ×ˢ B, F p ∂μ at hLow
  rw [hEq] at hLow
  have hp : π.real A * π.real B ≠ 0 := (mul_pos hπA hπB).ne'
  change (Real.exp (-(2 * β * (D + D'))) * rectangleFlow E k A B hB /
    (π.real A * π.real B)) * ((π.real A * π.real B) *
      (cellVariance E A f + cellVariance E B f + (cellMean E A f - cellMean E B f)^2)) ≤ _ at hLow
  rw [← mul_assoc, div_mul_cancel₀ _ hp] at hLow
  linarith

/-- On a disjoint family of good cells the actual chord-rectangle comparisons
supply the weights of the within-cell variance and cell-mean energy. -/
theorem goodPairDissip_iUnion_ge_chordCellVariance {ι : Type*} [Fintype ι] (hβ : 0 ≤ β)
    (E : PrincipalEigenpair Slice β) {k : ℕ} (hk : 0 < k)
    (G : ι → Set Cfg) (hG : ∀ i, MeasurableSet (G i))
    (hdis : Pairwise (fun i j => Disjoint (G i) (G j))) (D : ι → ℝ)
    (hD : ∀ i, ∀ U ∈ G i, ∀ V ∈ G i, edgeChordSum U V ≤ D i)
    (hπ : ∀ i, 0 < (groundStateMeasure E).real (G i)) (f : Obs) :
    let w := fun i j => (1 / 2 : ℝ) * Real.exp (-(2 * β * (D i + D j))) *
      rectangleFlow E k (G i) (G j) (hG j)
    (∑ i, ((∑ j, w i j) + (∑ j, w j i)) * cellVariance E (G i) f) +
      (∑ i, ∑ j, w i j * (cellMean E (G i) f - cellMean E (G j) f)^2) ≤
      goodPairDissip E k (⋃ i, G i) (MeasurableSet.iUnion hG) f := by
  intro w
  exact goodPairDissip_iUnion_ge_weighted_cellVariance E k G hG hdis f w fun i j =>
    cellPairDissip_ge_cellVariance_add_meanDiff hβ E hk (hG i) (hG j) (hD i) (hD j) (hπ i) (hπ j) f

#print axioms cellPairDissip_ge_cellVariance_add_meanDiff
#print axioms goodPairDissip_iUnion_ge_chordCellVariance

#print axioms rectangleFlow_iUnion_target_eq_sum

#print axioms goodPairDissip_iUnion_eq_sum_cellPairDissip
#print axioms goodPairDissip_iUnion_ge_weighted_cellVariance

#print axioms goodPairDissip_ge_cellCentered
#print axioms goodPairDissip_ge_physicalLag_cellCentered
#print axioms toronCap_exists_positive_goodPairDissip

private theorem rectangleFlow_add_compl (E : PrincipalEigenpair Slice β) (k : ℕ)
    (A G : Set Cfg) (hG : MeasurableSet G) :
    rectangleFlow E k A G hG + rectangleFlow E k A Gᶜ hG.compl =
      (groundStateMeasure E).real A := by
  let π := groundStateMeasure E
  let q := indicatorObs G hG
  let r := indicatorObs Gᶜ hG.compl
  have hqr : q + r = constObs Slice 1 := by
    ext U
    change indObs G hG U + indObs Gᶜ hG.compl U = 1
    by_cases hu : U ∈ G <;> simp [indObs_apply, hu]
  unfold rectangleFlow
  change (∫ U in A, ((doobMarkovOp E)^[k] q) U ∂π) +
    (∫ U in A, ((doobMarkovOp E)^[k] r) U ∂π) = _
  rw [← integral_add (((doobMarkovOp E)^[k] q).integrable _)
    (((doobMarkovOp E)^[k] r).integrable _)]
  change (∫ U in A, (((doobMarkovOp E)^[k] q) + ((doobMarkovOp E)^[k] r)) U ∂π) = _
  rw [← MathIR.YM.R2ZeroModeH2CoarseTransitionBridge.doobMarkovOp_iterate_add,
    hqr, doobMarkovOp_pow_const]
  change (∫ _ in A, (1 : ℝ) ∂π) = _
  rw [setIntegral_const, smul_eq_mul, mul_one]

/-- The good-pair energy controls within-cell variance and the actual cell-mean
graph up to a row-escape correction. The correction uses the original bad-set
mass and the full dissipation of the same test at the same lag. -/
theorem chordCellVariance_add_graph_le_goodPair_add_escape
    {ι : Type*} [Fintype ι] (hβ : 0 ≤ β) (E : PrincipalEigenpair Slice β)
    {k : ℕ} (hk : 0 < k) (A : ι → Set Cfg) (hA : ∀ i, MeasurableSet (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    {D δ : ℝ} (hD : ∀ i, ∀ U ∈ A i, ∀ V ∈ A i, edgeChordSum U V ≤ D)
    (hπ : ∀ i, 0 < (groundStateMeasure E).real (A i)) (hδ : 0 < δ) (f : Obs) :
    let α := Real.exp (-(2 * β * (D + D)))
    let C := Real.exp (2 * β * D)
    let G := ⋃ i, A i
    α * ((∑ i, (groundStateMeasure E).real (A i) * cellVariance E (A i) f) +
        (1 / 2 : ℝ) * ∑ i, ∑ j, rectangleFlow E k (A i) (A j) (hA j) *
          (cellMean E (A i) f - cellMean E (A j) f)^2) ≤
      goodPairDissip E k G (MeasurableSet.iUnion hA) f +
        α * C * ((1 + δ) * l2NormSq (groundStateMeasure E)
          (mask Gᶜ (MeasurableSet.iUnion hA).compl f) + 2 * (1 + δ⁻¹) * doobDissip E k f) := by
  classical
  let α := Real.exp (-(2 * β * (D + D)))
  let C := Real.exp (2 * β * D)
  let G := ⋃ i, A i
  let hG := MeasurableSet.iUnion hA
  let F (i j : ι) := rectangleFlow E k (A i) (A j) (hA j)
  let escape (i : ι) := rectangleFlow E k (A i) Gᶜ hG.compl
  let p (i : ι) := (groundStateMeasure E).real (A i)
  let V (i : ι) := cellVariance E (A i) f
  let H := ∑ i, ∑ j, F i j * (cellMean E (A i) f - cellMean E (A j) f)^2
  have hSym (i j : ι) : F j i = F i j := rectangleFlow_symm E k _ _ (hA j) (hA i)
  have hRow (i : ι) : ∑ j, F i j = p i - escape i := by
    change (∑ j, rectangleFlow E k (A i) (A j) (hA j)) = _
    rw [← rectangleFlow_iUnion_target_eq_sum E k (A i) A hA hdis]
    have h := rectangleFlow_add_compl E k (A i) G hG
    change rectangleFlow E k (A i) G hG = p i - escape i
    linarith only [h]
  have hPair := goodPairDissip_iUnion_ge_chordCellVariance hβ E hk A hA hdis
    (fun _ => D) hD hπ f
  have hWithin :
      (∑ i, ((∑ j, (1 / 2 : ℝ) * α * F i j) +
        (∑ j, (1 / 2 : ℝ) * α * F j i)) * V i) =
        α * ∑ i, (p i - escape i) * V i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [hSym i]
    rw [← Finset.mul_sum, hRow]
    ring
  have hGraph :
      (∑ i, ∑ j, ((1 / 2 : ℝ) * α * F i j) *
        (cellMean E (A i) f - cellMean E (A j) f)^2) = α * ((1 / 2 : ℝ) * H) := by
    simp only [H, Finset.mul_sum, mul_assoc]
    ring_nf
  change (∑ i, ((∑ j, (1 / 2 : ℝ) * α * F i j) +
      (∑ j, (1 / 2 : ℝ) * α * F j i)) * V i) +
    (∑ i, ∑ j, ((1 / 2 : ℝ) * α * F i j) *
      (cellMean E (A i) f - cellMean E (A j) f)^2) ≤ goodPairDissip E k G hG f at hPair
  rw [hWithin, hGraph] at hPair
  have hEscape : (∑ i, escape i * V i) ≤
      C * ((1 + δ) * l2NormSq (groundStateMeasure E) (mask Gᶜ hG.compl f) +
        2 * (1 + δ⁻¹) * doobDissip E k f) := by
    refine le_trans ?_ (sum_cellEscapeNormSq_le_badMass_add_doobDissip hβ E hk A hA hdis
      G hG (fun i => Set.subset_iUnion A i) hπ hD hδ f)
    refine Finset.sum_le_sum fun i _ => ?_
    have hnon : 0 ≤ escape i := by
      change 0 ≤ rectangleFlow E k (A i) Gᶜ hG.compl
      rw [← stationaryPairLaw_real_prod E k (hA i) hG.compl]
      exact ENNReal.toReal_nonneg
    rw [show rectangleFlow E k (A i) Gᶜ hG.compl = escape i from rfl,
      div_mul_eq_mul_div, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hnon
    unfold V
    rw [cellVariance_eq_secondMoment E (A i) f (hπ i), mask_normSq]
    exact sub_le_self _ (sq_nonneg _)
  have hExpand : (∑ i, (p i - escape i) * V i) =
      (∑ i, p i * V i) - ∑ i, escape i * V i := by
    simp only [sub_mul, Finset.sum_sub_distrib]
  rw [hExpand] at hPair
  have hα : 0 ≤ α := Real.exp_nonneg _
  have hBudget := mul_le_mul_of_nonneg_left hEscape hα
  change α * ((∑ i, p i * V i) + (1 / 2 : ℝ) * H) ≤ _
  linarith only [hPair, hBudget]

#print axioms chordCellVariance_add_graph_le_goodPair_add_escape

open ProbabilityTheory
open scoped ENNReal

/-- Stationary sampled Wilson endpoints are exchangeable by reversibility. -/
theorem stationaryPairLaw_map_swap (E : PrincipalEigenpair Slice β) (k : ℕ) :
    Measure.map Prod.swap (stationaryPairLaw E k) = stationaryPairLaw E k := by
  apply Measure.ext_prod
  intro A B hA hB
  rw [Measure.map_apply measurable_swap (hA.prod hB)]
  rw [show Prod.swap ⁻¹' (A ×ˢ B) = B ×ˢ A from by ext p; simp [and_comm]]
  have h := rectangleFlow_symm E k A B hA hB
  rw [← stationaryPairLaw_real_prod E k hA hB, ← stationaryPairLaw_real_prod E k hB hA] at h
  have h' := congrArg ENNReal.ofReal h
  simpa [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using h'.symm

theorem pairDiffSq_integrable (f : Obs) (μ : Measure (Cfg × Cfg)) [IsFiniteMeasure μ] :
    Integrable (fun p => (f p.1 - f p.2)^2) μ := by
  obtain ⟨B, hB, hf⟩ := f.nonneg_bound
  have hm : Measurable (fun p : Cfg × Cfg => (f p.1 - f p.2)^2) :=
    ((f.measurable.comp measurable_fst).sub (f.measurable.comp measurable_snd)).pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable ((2 * B)^2)
    (Filter.Eventually.of_forall fun p => ?_)
  have ha : |f p.1 - f p.2| ≤ 2 * B :=
    (abs_sub _ _).trans (by linarith [hf p.1, hf p.2])
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_le_sq.mpr (by simpa only [abs_of_nonneg (show 0 ≤ 2 * B by positivity)] using ha)

theorem twice_cellPairDissip_eq_integral
    (E : PrincipalEigenpair Slice β) (k : ℕ)
    {A B : Set Cfg} (hA : MeasurableSet A) (hB : MeasurableSet B) (f : Obs) :
    2 * cellPairDissip E k A B hA hB f =
      ∫ p in A ×ˢ B, (f p.1 - f p.2)^2 ∂stationaryPairLaw E k := by
  let F : Cfg × Cfg → ℝ := fun p => (f p.1 - f p.2)^2
  have hF : Measurable F :=
    ((f.measurable.comp measurable_fst).sub (f.measurable.comp measurable_snd)).pow_const 2
  rw [← integral_indicator (hA.prod hB), stationaryPairLaw_eq_map_fst E k,
    integral_map measurable_fst.aemeasurable (hF.indicator (hA.prod hB)).aestronglyMeasurable]
  have hpoint (p : ThreeSliceConfig Slice) :
      (A ×ˢ B).indicator F p.1 =
        indObs A hA (Ym p) * indObs B hB (Y0 p) * (f (Ym p) - f (Y0 p))^2 := by
    change (A ×ˢ B).indicator F p.1 =
      indObs A hA p.1.1 * indObs B hB p.1.2 * F p.1
    by_cases ha : p.1.1 ∈ A <;> by_cases hb : p.1.2 ∈ B <;> simp [indObs_apply, ha, hb]
  unfold cellPairDissip
  simp_rw [hpoint]
  ring

private theorem stationaryPairLaw_source_cell_domination (hβ : 0 ≤ β)
    (E : PrincipalEigenpair Slice β) {k : ℕ} (hk : 0 < k)
    {A B : Set Cfg} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {D : ℝ} (hD : ∀ U ∈ A, ∀ V ∈ A, edgeChordSum U V ≤ D)
    (hπA : 0 < (groundStateMeasure E).real A) :
    let π := groundStateMeasure E
    let μ := stationaryPairLaw E k
    let ν := Measure.map Prod.snd (μ.restrict (A ×ˢ B))
    ENNReal.ofReal ((Real.exp (2 * β * D) * π.real A)⁻¹) •
      ((π.restrict A).prod ν) ≤ μ.restrict (A ×ˢ B) := by
  dsimp only
  let π := groundStateMeasure E
  let μ := stationaryPairLaw E k
  let ν := Measure.map Prod.snd (μ.restrict (A ×ˢ B))
  let c := (Real.exp (2 * β * D) * π.real A)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (mul_nonneg (Real.exp_pos _).le hπA.le)
  have hrow {V : Cfg} (hV : V ∈ A) {C : Set Cfg} (hC : MeasurableSet C) :
      ENNReal.ofReal c * ν C ≤ doobKernelPow E k V (C ∩ B) := by
    have hν : ν C = μ (A ×ˢ (C ∩ B)) := by
      dsimp [ν]
      rw [Measure.map_apply measurable_snd hC, Measure.restrict_apply (measurable_snd hC)]
      congr 1
      ext p
      simp [and_left_comm]
    have hr := rectangleFlow_source_pointwise hβ E hk hA (hC.inter hB) hD hV
    rw [← stationaryPairLaw_real_prod E k hA (hC.inter hB)] at hr
    change (μ (A ×ˢ (C ∩ B))).toReal ≤ _ at hr
    rw [← hν] at hr
    have hkernel : (doobMarkovOp E)^[k] (indicatorObs (C ∩ B) (hC.inter hB)) V =
        (doobKernelPow E k V).real (C ∩ B) := by
      rw [← integral_doobKernelPow E k]
      change (∫ U, (C ∩ B).indicator (fun _ : Cfg => (1 : ℝ)) U
        ∂doobKernelPow E k V) = _
      rw [integral_indicator (hC.inter hB), setIntegral_const, smul_eq_mul, mul_one]
    rw [hkernel] at hr
    have hcPos : 0 < Real.exp (2 * β * D) * π.real A := mul_pos (Real.exp_pos _) hπA
    have hreal : c * ν.real C ≤ (doobKernelPow E k V).real (C ∩ B) := by
      change (Real.exp (2 * β * D) * π.real A)⁻¹ * (ν C).toReal ≤ _
      rw [← div_eq_inv_mul]
      apply (div_le_iff₀ hcPos).mpr
      rwa [mul_comm]
    have h' := ENNReal.ofReal_le_ofReal hreal
    rwa [Measure.real_def, Measure.real_def, ENNReal.ofReal_mul hc,
      ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)] at h'
  refine Measure.le_iff.2 fun Q hQ => ?_
  change (ENNReal.ofReal c • ((π.restrict A).prod ν)) Q ≤ μ.restrict (A ×ˢ B) Q
  rw [Measure.smul_apply, smul_eq_mul, Measure.prod_apply hQ,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Measure.restrict_apply hQ,
    show μ = stationaryPairLaw E k from rfl, stationaryPairLaw,
    Measure.compProd_apply (hQ.inter (hA.prod hB))]
  calc
    _ ≤ ∫⁻ V in A, doobKernelPow E k V (Prod.mk V ⁻¹' (Q ∩ (A ×ˢ B))) ∂π := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hA] with V hV
      have heq : Prod.mk V ⁻¹' (Q ∩ (A ×ˢ B)) = (Prod.mk V ⁻¹' Q) ∩ B := by
        ext W
        simp [hV]
      rw [heq]
      exact hrow hV (measurable_prodMk_left hQ)
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)

private theorem integral_cell_sq_diff_ge_variance (E : PrincipalEigenpair Slice β)
    {A : Set Cfg} (f : Obs) (hp : 0 < (groundStateMeasure E).real A) (z : Cfg) :
    (groundStateMeasure E).real A * cellVariance E A f ≤
      ∫ U in A, (f U - f z)^2 ∂groundStateMeasure E := by
  let π := groundStateMeasure E
  have h1 := f.integrable (π.restrict A)
  have h2 := (f.pow 2).integrable (π.restrict A)
  have hp' : π.real A ≠ 0 := hp.ne'
  have hid : (fun U => (f U - f z)^2) = fun U => f U ^ 2 - (2 * f z) * f U + (f z)^2 := by
    funext U
    ring
  change Integrable (fun U => (f U)^2) (π.restrict A) at h2
  have hsplit := integral_add (h2.sub (h1.const_mul (2 * f z)))
    (integrable_const ((f z)^2) (μ := π.restrict A))
  simp only [Pi.sub_apply] at hsplit
  rw [hid, hsplit, integral_sub h2 (h1.const_mul _), integral_const_mul, setIntegral_const,
    smul_eq_mul, cellVariance_eq_secondMoment E A f hp]
  have hnon : 0 ≤ π.real A * ((∫ U in A, f U ∂π) / π.real A - f z)^2 :=
    mul_nonneg hp.le (sq_nonneg _)
  change π.real A * ((∫ U in A, f U ^ 2 ∂π) / π.real A -
    ((∫ U in A, f U ∂π) / π.real A)^2) ≤ _
  have hmean := mul_div_cancel₀ (∫ U in A, f U ∂π) hp'
  have hsquare := mul_div_cancel₀ (∫ U in A, f U ^ 2 ∂π) hp'
  nlinarith only [hnon, congrArg (fun x : ℝ => (2 * f z) * x) hmean, hsquare]

/-- A source cell controls the actual squared increment on every outgoing
rectangle, even when the target region has no chord or positive-mass bound. -/
theorem twice_cellPairDissip_ge_sourceVariance (hβ : 0 ≤ β)
    (E : PrincipalEigenpair Slice β) {k : ℕ} (hk : 0 < k)
    {A B : Set Cfg} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {D : ℝ} (hD : ∀ U ∈ A, ∀ V ∈ A, edgeChordSum U V ≤ D)
    (hp : 0 < (groundStateMeasure E).real A) (f : Obs) :
    Real.exp (-(2 * β * D)) * rectangleFlow E k A B hB * cellVariance E A f ≤
      2 * cellPairDissip E k A B hA hB f := by
  let π := groundStateMeasure E
  let μ := stationaryPairLaw E k
  let ν := Measure.map Prod.snd (μ.restrict (A ×ˢ B))
  let c := (Real.exp (2 * β * D) * π.real A)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (mul_nonneg (Real.exp_pos _).le hp.le)
  have hν : ν.real Set.univ = rectangleFlow E k A B hB := by
    change (Measure.map Prod.snd (μ.restrict (A ×ˢ B)) Set.univ).toReal = _
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ]
    exact stationaryPairLaw_real_prod E k hA hB
  have hDom := stationaryPairLaw_source_cell_domination hβ E hk hA hB hD hp
  have hLow := integral_mono_measure hDom
    (Filter.Eventually.of_forall (fun p : Cfg × Cfg => sq_nonneg (f p.1 - f p.2)))
    ((pairDiffSq_integrable f μ).integrableOn (s := A ×ˢ B))
  rw [integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul,
    ← twice_cellPairDissip_eq_integral E k hA hB f] at hLow
  have hprod : π.real A * cellVariance E A f * ν.real Set.univ ≤
      ∫ p : Cfg × Cfg, (f p.1 - f p.2)^2 ∂((π.restrict A).prod ν) := by
    rw [integral_prod_symm _ (pairDiffSq_integrable f _)]
    calc
      _ = ∫ _ : Cfg, π.real A * cellVariance E A f ∂ν := by rw [integral_const, smul_eq_mul, mul_comm]
      _ ≤ _ := integral_mono (integrable_const _)
        (pairDiffSq_integrable f ((π.restrict A).prod ν)).integral_prod_right
        (integral_cell_sq_diff_ge_variance E f hp)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hprod hc).trans hLow)
  rw [hν]
  have hp' : π.real A ≠ 0 := hp.ne'
  dsimp only [c]
  rw [Real.exp_neg, mul_inv]
  calc
    _ = (Real.exp (2 * β * D))⁻¹ * (π.real A)⁻¹ *
        (π.real A * cellVariance E A f * rectangleFlow E k A B hB) := by
      field_simp [hp']
    _ ≤ _ := le_rfl

private theorem doobDissip_ge_goodPair_add_realCrossing {ι : Type*} [Fintype ι]
    (E : PrincipalEigenpair Slice β) (k : ℕ) (A : ι → Set Cfg) (hA : ∀ i, MeasurableSet (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j))) (f : Obs) :
    let G := ⋃ i, A i
    let hG := MeasurableSet.iUnion hA
    goodPairDissip E k G hG f +
      (∑ i, 2 * cellPairDissip E k (A i) Gᶜ (hA i) hG.compl f) ≤ doobDissip E k f := by
  dsimp only
  let G := ⋃ i, A i
  let hG := MeasurableSet.iUnion hA
  let μ := stationaryPairLaw E k
  let F : Cfg × Cfg → ℝ := fun p => (f p.1 - f p.2)^2
  have hF : Measurable F :=
    ((f.measurable.comp measurable_fst).sub (f.measurable.comp measurable_snd)).pow_const 2
  have hi := pairDiffSq_integrable f μ
  have hcross : (∑ i, 2 * cellPairDissip E k (A i) Gᶜ (hA i) hG.compl f) =
      ∫ p in G ×ˢ Gᶜ, F p ∂μ := by
    simp_rw [twice_cellPairDissip_eq_integral]
    change (∑ i, ∫ p in A i ×ˢ Gᶜ, F p ∂μ) = _
    rw [Set.iUnion_prod_const,
      integral_iUnion_fintype (fun i => (hA i).prod hG.compl)
        (fun i j hij => Set.disjoint_prod.mpr (Or.inl (hdis hij))) (fun _ => hi.integrableOn)]
  have hswap : (∫ p in Gᶜ ×ˢ G, F p ∂μ) = ∫ p in G ×ˢ Gᶜ, F p ∂μ := by
    rw [← integral_indicator (hG.compl.prod hG), ← integral_indicator (hG.prod hG.compl)]
    conv_lhs => rw [show μ = Measure.map Prod.swap μ from (stationaryPairLaw_map_swap E k).symm]
    rw [integral_map measurable_swap.aemeasurable (hF.indicator (hG.compl.prod hG)).aestronglyMeasurable]
    apply integral_congr_ae (Filter.Eventually.of_forall _)
    intro p
    have he : p.swap ∈ Gᶜ ×ˢ G ↔ p ∈ G ×ˢ Gᶜ := and_comm
    by_cases hp : p ∈ G ×ˢ Gᶜ
    · rw [Set.indicator_of_mem (he.mpr hp), Set.indicator_of_mem hp]
      change (f p.2 - f p.1)^2 = (f p.1 - f p.2)^2
      ring
    · rw [Set.indicator_of_notMem (fun h => hp (he.mp h)), Set.indicator_of_notMem hp]
  have hgg : 2 * goodPairDissip E k G hG f = ∫ p in G ×ˢ G, F p ∂μ :=
    twice_cellPairDissip_eq_integral E k hG hG f
  have hfull : 2 * doobDissip E k f = ∫ p, F p ∂μ := by
    rw [doobDissip_eq_half_stationaryPair_diff_sq, show μ = _ from stationaryPairLaw_eq_map_fst E k,
      integral_map measurable_fst.aemeasurable hF.aestronglyMeasurable]
    change 2 * ((1 / 2 : ℝ) * ∫ p, F p.1 ∂kStepThreeSliceLaw E k) = _
    ring
  have hd : Disjoint G Gᶜ := disjoint_compl_right
  have hadd : (∫ p in G ×ˢ G, F p ∂μ) + (∫ p in G ×ˢ Gᶜ, F p ∂μ) +
      (∫ p in Gᶜ ×ˢ G, F p ∂μ) ≤ ∫ p, F p ∂μ := by
    rw [← setIntegral_union (Set.disjoint_prod.mpr (Or.inr hd)) (hG.prod hG.compl)
      hi.integrableOn hi.integrableOn,
      ← setIntegral_union (Set.disjoint_union_left.mpr
        ⟨Set.disjoint_prod.mpr (Or.inl hd), Set.disjoint_prod.mpr (Or.inl hd)⟩)
        (hG.compl.prod hG) hi.integrableOn hi.integrableOn]
    exact setIntegral_le_integral hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  rw [hcross]
  linarith only [hadd, hgg, hswap, hfull]

private theorem orbit_indicator_eq_kernel_real (E : PrincipalEigenpair Slice β) (k : ℕ)
    {C : Set Cfg} (hC : MeasurableSet C) (U : Cfg) :
    (doobMarkovOp E)^[k] (indicatorObs C hC) U = (doobKernelPow E k U).real C := by
  rw [← integral_doobKernelPow E k (indicatorObs C hC) U]
  change (∫ V, C.indicator (fun _ => (1 : ℝ)) V ∂(doobKernelPow E k U)) = _
  rw [integral_indicator hC, setIntegral_const, smul_eq_mul, mul_one]

/-- Compare the squared increment through the actual invariant value of
the target observable. Arbitrary raw target sections are unnecessary. -/
private theorem orbit_pairDiffSq_compare (E : PrincipalEigenpair Slice β) (k : ℕ)
    {A B : Set Cfg} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (f : Obs) (hf : IsGaugeInvariantObs Slice f)
    (ν : Measure Cfg) [IsFiniteMeasure ν] {c : ℝ} (hc : 0 ≤ c)
    (hrow : ∀ V ∈ A, ∀ C : Set Cfg, MeasurableSet C → GaugeClosed C →
      ENNReal.ofReal c * ν C ≤ doobKernelPow E k V (C ∩ B)) :
    c * (∫ p : Cfg × Cfg, (f p.1 - f p.2)^2 ∂((groundStateMeasure E).restrict A).prod ν) ≤
      2 * cellPairDissip E k A B hA hB f := by
  let π := groundStateMeasure E
  let μ := stationaryPairLaw E k
  let into (p : Cfg × Cfg) : Cfg × ℝ := (p.1, f p.2)
  let F (p : Cfg × ℝ) := (f p.1 - p.2)^2
  have hm : Measurable into := measurable_fst.prodMk (f.measurable.comp measurable_snd)
  have hF : Measurable F := ((f.measurable.comp measurable_fst).sub measurable_snd).pow_const 2
  have hDom : Measure.map into (ENNReal.ofReal c • ((π.restrict A).prod ν)) ≤
      Measure.map into (μ.restrict (A ×ˢ B)) := by
    refine Measure.le_iff.2 fun Z hZ => ?_
    let Q := into ⁻¹' Z
    have hQ : MeasurableSet Q := hm hZ
    rw [Measure.map_apply hm hZ, Measure.map_apply hm hZ]
    change (ENNReal.ofReal c • ((π.restrict A).prod ν)) Q ≤ μ.restrict (A ×ˢ B) Q
    rw [Measure.smul_apply, smul_eq_mul, Measure.prod_apply hQ,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Measure.restrict_apply hQ,
      show μ = stationaryPairLaw E k from rfl, stationaryPairLaw,
      Measure.compProd_apply (hQ.inter (hA.prod hB))]
    calc
      _ ≤ ∫⁻ V in A, doobKernelPow E k V (Prod.mk V ⁻¹' (Q ∩ (A ×ˢ B))) ∂π := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hA] with V hV
        have heq : Prod.mk V ⁻¹' (Q ∩ (A ×ˢ B)) = (Prod.mk V ⁻¹' Q) ∩ B := by
          ext W
          simp [hV]
        rw [heq]
        apply hrow V hV _ (measurable_prodMk_left hQ)
        intro g W
        change (V, f (gaugeAct Slice g W)) ∈ Z ↔ (V, f W) ∈ Z
        rw [hf g W]
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
  have hInt : Integrable F (Measure.map into (μ.restrict (A ×ˢ B))) :=
    (integrable_map_measure hF.aestronglyMeasurable hm.aemeasurable).mpr
      (pairDiffSq_integrable f (μ.restrict (A ×ˢ B)))
  have hLow := integral_mono_measure hDom (Eventually.of_forall fun p => sq_nonneg (f p.1 - p.2)) hInt
  rw [integral_map hm.aemeasurable hF.aestronglyMeasurable,
    integral_map hm.aemeasurable hF.aestronglyMeasurable, integral_smul_measure,
    ENNReal.toReal_ofReal hc, smul_eq_mul] at hLow
  change _ ≤ ∫ p in A ×ˢ B, (f p.1 - f p.2)^2 ∂μ at hLow
  exact hLow.trans_eq (twice_cellPairDissip_eq_integral E k hA hB f).symm

private theorem orbitCellPairDissip_ge_cellVariance_add_meanDiff (hβ : 0 ≤ β)
    (E : PrincipalEigenpair Slice β) {k : ℕ} (hk : 0 < k)
    {A B : Set Cfg} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAg : GaugeClosed A) (hBg : GaugeClosed B)
    {D D' : ℝ} (hD : OrbitChordBound A D) (hD' : OrbitChordBound B D')
    (hπA : 0 < (groundStateMeasure E).real A) (hπB : 0 < (groundStateMeasure E).real B)
    (f : Obs) (hf : IsGaugeInvariantObs Slice f) :
    (1 / 2 : ℝ) * Real.exp (-(2 * β * (D + D'))) * rectangleFlow E k A B hB *
      (cellVariance E A f + cellVariance E B f + (cellMean E A f - cellMean E B f)^2) ≤
      cellPairDissip E k A B hA hB f := by
  let π := groundStateMeasure E
  let c := Real.exp (-(2 * β * (D + D'))) * rectangleFlow E k A B hB /
    (π.real A * π.real B)
  have hnon : 0 ≤ c := by
    have hflow : 0 ≤ rectangleFlow E k A B hB := by
      rw [← stationaryPairLaw_real_prod E k hA hB]
      exact ENNReal.toReal_nonneg
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le hflow) (mul_nonneg hπA.le hπB.le)
  have h := orbit_pairDiffSq_compare E k hA hB f hf (π.restrict B) hnon
    (fun V hV C hC hCg => by
      rw [Measure.restrict_apply hC]
      have hBCg : GaugeClosed (C ∩ B) := fun g U => and_congr (hCg g U) (hBg g U)
      have h' := rectangleFlow_cross_orbit_row hβ E hk hA hB (hC.inter hB)
        hAg hBCg Set.inter_subset_right hD hD' hπA hπB hV
      rw [orbit_indicator_eq_kernel_real E k (hC.inter hB)] at h'
      have h'' : ENNReal.ofReal (c * (π (C ∩ B)).toReal) ≤
          ENNReal.ofReal ((doobKernelPow E k V (C ∩ B)).toReal) := ENNReal.ofReal_le_ofReal h'
      rwa [ENNReal.ofReal_mul hnon,
        ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)] at h'')
  rw [integral_cellProduct_sq_diff E A B f hπA hπB] at h
  change (Real.exp (-(2 * β * (D + D'))) * rectangleFlow E k A B hB /
    (π.real A * π.real B)) * ((π.real A * π.real B) *
      (cellVariance E A f + cellVariance E B f + (cellMean E A f - cellMean E B f)^2)) ≤ _ at h
  rw [← mul_assoc, div_mul_cancel₀ _ (mul_pos hπA hπB).ne'] at h
  linarith

private theorem twice_orbitCellPairDissip_ge_sourceVariance (hβ : 0 ≤ β)
    (E : PrincipalEigenpair Slice β) {k : ℕ} (hk : 0 < k)
    {A B : Set Cfg} (hA : MeasurableSet A) (hB : MeasurableSet B) (hBg : GaugeClosed B)
    {D : ℝ} (hD : OrbitChordBound A D)
    (hp : 0 < (groundStateMeasure E).real A) (f : Obs) (hf : IsGaugeInvariantObs Slice f) :
    Real.exp (-(2 * β * D)) * rectangleFlow E k A B hB * cellVariance E A f ≤
      2 * cellPairDissip E k A B hA hB f := by
  let π := groundStateMeasure E
  let μ := stationaryPairLaw E k
  let ν := Measure.map Prod.snd (μ.restrict (A ×ˢ B))
  let c := (Real.exp (2 * β * D) * π.real A)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (mul_nonneg (Real.exp_pos _).le hp.le)
  have hν : ν.real Set.univ = rectangleFlow E k A B hB := by
    change (Measure.map Prod.snd (μ.restrict (A ×ˢ B)) Set.univ).toReal = _
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ]
    exact stationaryPairLaw_real_prod E k hA hB
  have hLow := orbit_pairDiffSq_compare E k hA hB f hf ν hc
    (fun V hV C hC hCg => by
      have hBCg : GaugeClosed (C ∩ B) := fun g U => and_congr (hCg g U) (hBg g U)
      have hνC : ν C = μ (A ×ˢ (C ∩ B)) := by
        dsimp [ν]
        rw [Measure.map_apply measurable_snd hC, Measure.restrict_apply (measurable_snd hC)]
        congr 1
        ext p
        simp [and_left_comm]
      have h := rectangleFlow_source_orbit_pointwise hβ E hk hA (hC.inter hB) hBCg hD hV
      rw [← stationaryPairLaw_real_prod E k hA (hC.inter hB),
        orbit_indicator_eq_kernel_real E k (hC.inter hB)] at h
      change (μ (A ×ˢ (C ∩ B))).toReal ≤ _ at h
      rw [← hνC] at h
      have hcPos : 0 < Real.exp (2 * β * D) * π.real A := mul_pos (Real.exp_pos _) hp
      have hreal : c * ν.real C ≤ (doobKernelPow E k V).real (C ∩ B) := by
        change (Real.exp (2 * β * D) * π.real A)⁻¹ * (ν C).toReal ≤ _
        rw [← div_eq_inv_mul]
        apply (div_le_iff₀ hcPos).mpr
        rwa [mul_comm]
      have h' := ENNReal.ofReal_le_ofReal hreal
      rwa [Measure.real_def, Measure.real_def, ENNReal.ofReal_mul hc,
        ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)] at h')
  have hprod : π.real A * cellVariance E A f * ν.real Set.univ ≤
      ∫ p : Cfg × Cfg, (f p.1 - f p.2)^2 ∂((π.restrict A).prod ν) := by
    rw [integral_prod_symm _ (pairDiffSq_integrable f _)]
    calc
      _ = ∫ _ : Cfg, π.real A * cellVariance E A f ∂ν := by rw [integral_const, smul_eq_mul, mul_comm]
      _ ≤ _ := integral_mono (integrable_const _)
        (pairDiffSq_integrable f ((π.restrict A).prod ν)).integral_prod_right
        (integral_cell_sq_diff_ge_variance E f hp)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hprod hc).trans hLow)
  rw [hν]
  dsimp only [c]
  rw [Real.exp_neg, mul_inv]
  field_simp [hp.ne']
  rw [mul_div_cancel_right₀ _ hp.ne']

/-- Crossing increments of the original test recover the variance carried
by escaping rows. The full stationary dissipation therefore controls the
within-cell variance and the good-cell graph with no subtraction. -/
private theorem cellVariance_add_graph_le_fullDissipation_of_pairs
    {ι : Type*} [Fintype ι] (hβ : 0 ≤ β) (E : PrincipalEigenpair Slice β)
    {k : ℕ} (A : ι → Set Cfg) (hA : ∀ i, MeasurableSet (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    {D : ℝ} (hD0 : 0 ≤ D)
    (hπ : ∀ i, 0 < (groundStateMeasure E).real (A i)) (f : Obs)
    (hPairRule : ∀ i j, (1 / 2 : ℝ) * Real.exp (-(2 * β * (D + D))) *
      rectangleFlow E k (A i) (A j) (hA j) *
      (cellVariance E (A i) f + cellVariance E (A j) f + (cellMean E (A i) f - cellMean E (A j) f)^2) ≤
        cellPairDissip E k (A i) (A j) (hA i) (hA j) f)
    (hEscapeRule : ∀ i, Real.exp (-(2 * β * D)) *
      rectangleFlow E k (A i) (⋃ j, A j)ᶜ (MeasurableSet.iUnion hA).compl * cellVariance E (A i) f ≤
        2 * cellPairDissip E k (A i) (⋃ j, A j)ᶜ (hA i) (MeasurableSet.iUnion hA).compl f) :
    Real.exp (-(2 * β * (D + D))) *
      ((∑ i, (groundStateMeasure E).real (A i) * cellVariance E (A i) f) +
        (1 / 2 : ℝ) * ∑ i, ∑ j, rectangleFlow E k (A i) (A j) (hA j) *
          (cellMean E (A i) f - cellMean E (A j) f)^2) ≤ doobDissip E k f := by
  classical
  let α := Real.exp (-(2 * β * (D + D)))
  let γ := Real.exp (-(2 * β * D))
  let G := ⋃ i, A i
  let hG := MeasurableSet.iUnion hA
  let F (i j : ι) := rectangleFlow E k (A i) (A j) (hA j)
  let escape (i : ι) := rectangleFlow E k (A i) Gᶜ hG.compl
  let p (i : ι) := (groundStateMeasure E).real (A i)
  let V (i : ι) := cellVariance E (A i) f
  let H := ∑ i, ∑ j, F i j * (cellMean E (A i) f - cellMean E (A j) f)^2
  have hα : α ≤ γ := by
    dsimp [α, γ]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hβ hD0]
  have hSym (i j : ι) : F j i = F i j := rectangleFlow_symm E k _ _ (hA j) (hA i)
  have hRow (i : ι) : ∑ j, F i j = p i - escape i := by
    change (∑ j, rectangleFlow E k (A i) (A j) (hA j)) = _
    rw [← rectangleFlow_iUnion_target_eq_sum E k (A i) A hA hdis]
    have h := rectangleFlow_add_compl E k (A i) G hG
    change rectangleFlow E k (A i) G hG = p i - escape i
    linarith only [h]
  have hPair := goodPairDissip_iUnion_ge_weighted_cellVariance E k A hA hdis f
    (fun i j => (1 / 2 : ℝ) * α * F i j) hPairRule
  have hWithin :
      (∑ i, ((∑ j, (1 / 2 : ℝ) * α * F i j) + (∑ j, (1 / 2 : ℝ) * α * F j i)) * V i) =
        α * ∑ i, (p i - escape i) * V i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [hSym i]
    rw [← Finset.mul_sum, hRow]
    ring
  have hGraph :
      (∑ i, ∑ j, ((1 / 2 : ℝ) * α * F i j) * (cellMean E (A i) f - cellMean E (A j) f)^2) =
        α * ((1 / 2 : ℝ) * H) := by
    simp only [H, Finset.mul_sum, mul_assoc]
    ring_nf
  change (∑ i, ((∑ j, (1 / 2 : ℝ) * α * F i j) + (∑ j, (1 / 2 : ℝ) * α * F j i)) * V i) +
      (∑ i, ∑ j, ((1 / 2 : ℝ) * α * F i j) * (cellMean E (A i) f - cellMean E (A j) f)^2) ≤
        goodPairDissip E k G hG f at hPair
  rw [hWithin, hGraph] at hPair
  have hEscape : α * (∑ i, escape i * V i) ≤
      ∑ i, 2 * cellPairDissip E k (A i) Gᶜ (hA i) hG.compl f := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hflow : 0 ≤ escape i := by
      change 0 ≤ rectangleFlow E k (A i) Gᶜ hG.compl
      rw [← stationaryPairLaw_real_prod E k (hA i) hG.compl]
      exact ENNReal.toReal_nonneg
    have hvar : 0 ≤ V i := div_nonneg (integral_nonneg fun _ => sq_nonneg _) (hπ i).le
    have hcell := hEscapeRule i
    change γ * escape i * V i ≤ _ at hcell
    exact (mul_le_mul_of_nonneg_right hα (mul_nonneg hflow hvar)).trans
      (by simpa only [← mul_assoc] using hcell)
  have ht := doobDissip_ge_goodPair_add_realCrossing E k A hA hdis f
  change α * ((∑ i, p i * V i) + (1 / 2 : ℝ) * H) ≤ _
  simp only [sub_mul, Finset.sum_sub_distrib] at hPair
  linarith only [hPair, hEscape, ht]

/-- Full dissipation for cells whose raw chord diameters are bounded. -/
theorem chordCellVariance_add_graph_le_fullDissipation
    {ι : Type*} [Fintype ι] (hβ : 0 ≤ β) (E : PrincipalEigenpair Slice β)
    {k : ℕ} (hk : 0 < k) (A : ι → Set Cfg) (hA : ∀ i, MeasurableSet (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ i, ∀ U ∈ A i, ∀ V ∈ A i, edgeChordSum U V ≤ D)
    (hπ : ∀ i, 0 < (groundStateMeasure E).real (A i)) (f : Obs) :
    Real.exp (-(2 * β * (D + D))) *
      ((∑ i, (groundStateMeasure E).real (A i) * cellVariance E (A i) f) +
        (1 / 2 : ℝ) * ∑ i, ∑ j, rectangleFlow E k (A i) (A j) (hA j) *
          (cellMean E (A i) f - cellMean E (A j) f)^2) ≤ doobDissip E k f :=
  cellVariance_add_graph_le_fullDissipation_of_pairs hβ E (k := k) A hA hdis hD0 hπ f
    (fun i j => cellPairDissip_ge_cellVariance_add_meanDiff hβ E hk (hA i) (hA j)
      (hD i) (hD j) (hπ i) (hπ j) f)
    (fun i => twice_cellPairDissip_ge_sourceVariance hβ E hk (hA i)
      (MeasurableSet.iUnion hA).compl (hD i) (hπ i) f)

/-- The original Wilson crossing increments and flows control orbit-cell
variances for gauge-invariant tests. Kinetic comparison uses only the
orbital chord diameter of each good cell. -/
theorem orbitCellVariance_add_graph_le_fullDissipation
    {ι : Type*} [Fintype ι] (hβ : 0 ≤ β) (E : PrincipalEigenpair Slice β)
    {k : ℕ} (hk : 0 < k) (A : ι → Set Cfg) (hA : ∀ i, MeasurableSet (A i))
    (hAg : ∀ i, GaugeClosed (A i)) (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ i, OrbitChordBound (A i) D)
    (hπ : ∀ i, 0 < (groundStateMeasure E).real (A i)) (f : Obs) (hf : IsGaugeInvariantObs Slice f) :
    Real.exp (-(2 * β * (D + D))) *
      ((∑ i, (groundStateMeasure E).real (A i) * cellVariance E (A i) f) +
        (1 / 2 : ℝ) * ∑ i, ∑ j, rectangleFlow E k (A i) (A j) (hA j) *
          (cellMean E (A i) f - cellMean E (A j) f)^2) ≤ doobDissip E k f := by
  have hGc : GaugeClosed (⋃ i, A i)ᶜ := by
    intro g U
    simp only [Set.mem_compl_iff, Set.mem_iUnion]
    exact not_congr (exists_congr fun i => hAg i g U)
  exact cellVariance_add_graph_le_fullDissipation_of_pairs hβ E (k := k) A hA hdis hD0 hπ f
    (fun i j => orbitCellPairDissip_ge_cellVariance_add_meanDiff hβ E hk (hA i) (hA j)
      (hAg i) (hAg j) (hD i) (hD j) (hπ i) (hπ j) f hf)
    (fun i => twice_orbitCellPairDissip_ge_sourceVariance hβ E hk (hA i)
      (MeasurableSet.iUnion hA).compl hGc (hD i) (hπ i) f hf)

#print axioms twice_cellPairDissip_ge_sourceVariance
#print axioms chordCellVariance_add_graph_le_fullDissipation
#print axioms orbitCellVariance_add_graph_le_fullDissipation


end
end MathIR.YM.SU2WilsonGoodCellCoercivity

#print axioms MathIR.YM.SU2WilsonGoodCellCoercivity.goodMass_mul_cellVariance_ge_of_centered
