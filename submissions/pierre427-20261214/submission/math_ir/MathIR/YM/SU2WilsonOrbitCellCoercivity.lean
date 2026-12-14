import MathIR.YM.SU2ToronCapTwoTime
import MathIR.YM.SU2LocalWilsonMetropolisCoercivityBridge

/-!
# Gauge-quotient cells in the Wilson endpoint graph

Raw link diameters charge motion along gauge orbits. On gauge-invariant
cells the actual Wilson transition admits the sharper comparison after
aligning the endpoints by a spatial gauge transformation.
-/

set_option autoImplicit false

namespace MathIR.YM.SU2WilsonOrbitCellCoercivity

open MeasureTheory
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.SU2HaarWeylPushforward (halfReTr continuous_halfReTr)
open MathIR.YM.R2ZeroModeCoordinate
open MathIR.YM.R2ZeroModeH2ToronNonDominationBridge (toronDefect continuous_toronDefect toronDefect_zero_on_abelianToron)
open MathIR.YM.SU2WilsonToronNullSet (sliceHaar_transverseDefect_zero_eq_zero groundStateMeasure_absolutelyContinuous_sliceHaar)
open MathIR.YM.SU2SlabLocalDensityRatio
open MathIR.YM.SU2ToronCapTwoTime
open MathIR.YM.SU2LocalWilsonMetropolisCoercivity (su2ChordSq su2ChordSq_eq_sum_sq)
open MathIR.YM.SU2UnitaryTraceChessboardEscape (badSliceSet measurableSet_badSliceSet s3DistSq s3DistSq_mul_left s3DistSq_mul_right)
open MathIR.YM.SU2StrongCouplingTerminalTransferGap
  (doobMarkovOp_iterate_preserves_gaugeInvariant)
open MathIR.YM.R2ZeroModeH2CoarseTransitionBridge
  (doobMarkovOp_iterate_nonneg)
open MathIR.YM.R2ZeroModeH2TransverseBandBridge (indicatorObs groundStateMeasure_open_pos)
open scoped BigOperators Topology

noncomputable section

variable {L : ℕ} [NeZero L] {β : ℝ}

local notation "S" => spatialTorus3D L
local notation "Cfg" => SpatialConfig (spatialTorus3D L)
local notation "Obs" => BoundedMeasurableObs Cfg

/-- The event depends on the spatial gauge orbit. -/
def GaugeClosed (B : Set Cfg) : Prop :=
  ∀ (g : GaugeGroup S) (U : Cfg), gaugeAct S g U ∈ B ↔ U ∈ B

/-- The diameter after displacing each pair along its spatial gauge orbits. -/
def OrbitChordBound (B : Set Cfg) (D : ℝ) : Prop :=
  ∀ U ∈ B, ∀ V ∈ B, ∃ g : GaugeGroup S, edgeChordSum V (gaugeAct S g U) ≤ D

/-- All original spatial chessboard tags survive passing to gauge orbits. -/
theorem gaugeClosed_goodSlice (Q : Finset (S).Plaq) (ε : ℝ) :
    GaugeClosed (L := L) (badSliceSet (L := L) Q ε)ᶜ := by
  intro g U
  simp [badSliceSet, halfReTr_plaqHolonomy_gauge_invariant]

private theorem indicatorObs_nonneg {B : Set Cfg} (hB : MeasurableSet B) (U : Cfg) :
    0 ≤ indicatorObs B hB U := Set.indicator_nonneg (fun _ _ => zero_le_one) _

private theorem isGaugeInvariant_indicator {B : Set Cfg} (hB : MeasurableSet B)
    (hBg : GaugeClosed B) : IsGaugeInvariantObs S (indicatorObs B hB) := by
  intro g U
  change B.indicator (fun _ => (1 : ℝ)) (gaugeAct S g U) =
    B.indicator (fun _ => (1 : ℝ)) U
  by_cases hU : U ∈ B
  · simp [hU, (hBg g U).2 hU]
  · have hgU : gaugeAct S g U ∉ B := fun h => hU ((hBg g U).1 h)
    simp [hU, hgU]

/-- Exact row comparison on gauge-invariant transition tests. The raw
displacement is measured only after bringing the starting orbits together. -/
theorem doobIterate_le_of_orbit_chord (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) {k : ℕ} (hk : 0 < k)
    (f : Obs) (hf : ∀ U, 0 ≤ f U) (hFg : IsGaugeInvariantObs S f)
    {U V : Cfg} {D : ℝ} (hUV : ∃ g : GaugeGroup S, edgeChordSum V (gaugeAct S g U) ≤ D) :
    (doobMarkovOp E)^[k] f U ≤ Real.exp (2 * β * D) * (doobMarkovOp E)^[k] f V := by
  obtain ⟨g, hg⟩ := hUV
  let P := (doobMarkovOp E)^[k]
  have hPg := doobMarkovOp_iterate_preserves_gaugeInvariant E k hFg g U
  rw [← hPg]
  exact (doobIterate_le_of_start_chord hβ E hk f hf (gaugeAct S g U) V).trans
    (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hg (by positivity)))
      (doobMarkovOp_iterate_nonneg E k hf V))

/-- A pointwise row reads the same gauge-invariant target event as its
orbit-cell average, with only the orbit-aligned kinetic factor. -/
theorem rectangleFlow_source_orbit_pointwise (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) {k : ℕ} (hk : 0 < k)
    {A C : Set Cfg} (hA : MeasurableSet A) (hC : MeasurableSet C)
    (hCg : GaugeClosed C) {D : ℝ} (hD : OrbitChordBound A D)
    {V : Cfg} (hV : V ∈ A) :
    rectangleFlow E k A C hC ≤
      (Real.exp (2 * β * D) * (groundStateMeasure E).real A) *
        (doobMarkovOp E)^[k] (indicatorObs C hC) V := by
  let π := groundStateMeasure E
  let P := (doobMarkovOp E)^[k] (indicatorObs C hC)
  let c := Real.exp (2 * β * D)
  calc
    _ ≤ ∫ _ in A, c * P V ∂π := setIntegral_mono_on
      (P.integrable π).integrableOn (integrable_const _).integrableOn hA fun U hU =>
        doobIterate_le_of_orbit_chord hβ E hk _ (indicatorObs_nonneg hC)
          (isGaugeInvariant_indicator hC hCg) (hD U hU V hV)
    _ = _ := by rw [setIntegral_const, smul_eq_mul]; ring

private theorem rectangleFlow_source_orbit (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) {k : ℕ} (hk : 0 < k)
    {G B C : Set Cfg} (hG : MeasurableSet G) (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hBg : B ⊆ G) (hCg : GaugeClosed C)
    {D : ℝ} (hD : OrbitChordBound G D) :
    (groundStateMeasure E).real B * rectangleFlow E k G C hC ≤
      (Real.exp (2 * β * D) * (groundStateMeasure E).real G) * rectangleFlow E k B C hC := by
  let π := groundStateMeasure E
  let P := (doobMarkovOp E)^[k] (indicatorObs C hC)
  let c := Real.exp (2 * β * D)
  calc
    _ = ∫ _ in B, rectangleFlow E k G C hC ∂π := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ V in B, (c * π.real G) * P V ∂π := setIntegral_mono_on
      (integrable_const _).integrableOn ((P.integrable π).const_mul _).integrableOn hB
      (fun U hU => rectangleFlow_source_orbit_pointwise hβ E hk hG hC hCg hD (hBg hU))
    _ = _ := by rw [integral_const_mul]; rfl

/-- Two orbit-aligned cells dominate each invariant row section at the
coefficient of their actual cross-cell probability. -/
theorem rectangleFlow_cross_orbit_row (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) {k : ℕ} (hk : 0 < k)
    {A B C : Set Cfg} (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hAg : GaugeClosed A) (hCg : GaugeClosed C) (hCB : C ⊆ B)
    {D D' : ℝ} (hD : OrbitChordBound A D) (hD' : OrbitChordBound B D')
    (hπA : 0 < (groundStateMeasure E).real A)
    (hπB : 0 < (groundStateMeasure E).real B) {V : Cfg} (hV : V ∈ A) :
    (Real.exp (-(2 * β * (D + D'))) * rectangleFlow E k A B hB /
        ((groundStateMeasure E).real A * (groundStateMeasure E).real B)) *
      (groundStateMeasure E).real C ≤ (doobMarkovOp E)^[k] (indicatorObs C hC) V := by
  let π := groundStateMeasure E
  let c := Real.exp (2 * β * D) * π.real A
  let d := Real.exp (2 * β * D') * π.real B
  have hc : 0 < c := mul_pos (Real.exp_pos _) hπA
  have hd : 0 < d := mul_pos (Real.exp_pos _) hπB
  have hBC := rectangleFlow_source_orbit hβ E hk hB hC hA hCB hAg hD'
  rw [rectangleFlow_symm E k B A hB hA, rectangleFlow_symm E k C A hC hA] at hBC
  change π.real C * rectangleFlow E k A B hB ≤ d * rectangleFlow E k A C hC at hBC
  have hAC := rectangleFlow_source_orbit_pointwise hβ E hk hA hC hCg hD hV
  change rectangleFlow E k A C hC ≤ c * _ at hAC
  have h := hBC.trans (mul_le_mul_of_nonneg_left hAC hd.le)
  have hcd : d * c = Real.exp (2 * β * (D + D')) * (π.real A * π.real B) := by
    dsimp only [d, c]
    rw [show 2 * β * (D + D') = 2 * β * D + 2 * β * D' from by ring, Real.exp_add]
    ring
  let u := (doobMarkovOp E)^[k] (indicatorObs C hC) V
  have hdiv : π.real C * rectangleFlow E k A B hB / (d * c) ≤ u := by
    apply (div_le_iff₀ (mul_pos hd hc)).mpr
    calc
      _ ≤ d * (c * u) := h
      _ = _ := by ring
  calc
    _ = π.real C * rectangleFlow E k A B hB / (d * c) := by
      rw [hcd, Real.exp_neg]
      dsimp only [π]
      field_simp [(Real.exp_pos (2 * β * (D + D'))).ne', hπA.ne', hπB.ne']
    _ ≤ _ := hdiv

/-- The actual between-cell rectangle flow on an orbit-small neighborhood.
Both subsets and the host preserve gauge orbits. The exact Wilson return
flow of the host is retained. -/
theorem rectangleFlow_ge_of_orbit_cell (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) {k : ℕ} (hk : 0 < k)
    {G B C : Set Cfg} (hG : MeasurableSet G) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hGin : GaugeClosed G) (hCin : GaugeClosed C)
    (hBG : B ⊆ G) (hCG : C ⊆ G) (hp : 0 < (groundStateMeasure E).real G)
    {D : ℝ} (hD : OrbitChordBound G D) :
    Real.exp (-(4 * β * D)) *
      ((groundStateMeasure E).real B / (groundStateMeasure E).real G) *
      ((groundStateMeasure E).real C / (groundStateMeasure E).real G) *
        rectangleFlow E k G G hG ≤ rectangleFlow E k B C hC := by
  let π := groundStateMeasure E
  let a := Real.exp (2 * β * D)
  let c := a * π.real G
  have ha : 0 < a := Real.exp_pos _
  have hc : 0 < c := mul_pos ha hp
  have hGC := rectangleFlow_source_orbit hβ E hk hG hC hG hCG hGin hD
  rw [rectangleFlow_symm E k C G hC hG] at hGC
  have hBC := rectangleFlow_source_orbit hβ E hk hG hB hC hBG hCin hD
  have hsq : π.real B * π.real C * rectangleFlow E k G G hG ≤
      c ^ 2 * rectangleFlow E k B C hC := by
    change π.real C * rectangleFlow E k G G hG ≤ c * rectangleFlow E k G C hC at hGC
    change π.real B * rectangleFlow E k G C hC ≤ c * rectangleFlow E k B C hC at hBC
    calc
      _ = π.real B * (π.real C * rectangleFlow E k G G hG) := by ring
      _ ≤ π.real B * (c * rectangleFlow E k G C hC) :=
        mul_le_mul_of_nonneg_left hGC ENNReal.toReal_nonneg
      _ = c * (π.real B * rectangleFlow E k G C hC) := by ring
      _ ≤ c * (c * rectangleFlow E k B C hC) := mul_le_mul_of_nonneg_left hBC hc.le
      _ = _ := by ring
  have hcInv : Real.exp (-(4 * β * D)) = a⁻¹ ^ 2 := by
    dsimp [a]
    rw [← Real.exp_neg, pow_two, ← Real.exp_add]
    congr 1
    ring
  calc
    _ = (π.real B * π.real C * rectangleFlow E k G G hG) / c^2 := by
      rw [hcInv]
      dsimp [c, π]
      field_simp [ha.ne', hp.ne']
    _ ≤ _ := (div_le_iff₀ (sq_pos_of_pos hc)).mpr (by simpa only [mul_comm (rectangleFlow E k B C hC)] using hsq)

/-- A physical gauge cell contains a pair of raw representatives at chord
distance at least two. This includes the tagged good events whenever they
are nonempty. -/
theorem rawChord_ge_two_of_gaugeClosed {G : Set Cfg} (hG : GaugeClosed G)
    (hGn : G.Nonempty) (he : ∃ e : (S).Edge, (S).src e ≠ (S).dst e) :
    ∃ U ∈ G, ∃ V ∈ G, 2 ≤ edgeChordSum U V := by
  classical
  obtain ⟨U, hU⟩ := hGn
  obtain ⟨e, he⟩ := he
  let g : GaugeGroup S := fun x => if x = (S).src e then su2NegOne else 1
  let V := gaugeAct S g U
  have hV : V ∈ G := (hG g U).2 hU
  have heV : V e = su2NegOne * U e := by
    simp [V, gaugeAct, g, Ne.symm he]
  refine ⟨V, hV, U, hU, ?_⟩
  change 2 ≤ ∑ j, Real.sqrt (s3DistSq (V j) (U j))
  have hChord : Real.sqrt (s3DistSq (V e) (U e)) = 2 := by
    have hsq : s3DistSq (V e) (U e) = su2ChordSq (V e) (U e) :=
      (su2ChordSq_eq_sum_sq _ _).symm
    rw [hsq, heV, su2ChordSq, mul_assoc, mul_inv_cancel,
      halfReTr_su2NegOne_mul, halfReTr_one]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : 0 ≤ (2 : ℝ))]
  rw [← hChord]
  exact Finset.single_le_sum (f := fun j => Real.sqrt (s3DistSq (V j) (U j)))
    (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ e)

/-- A raw-diameter likelihood bound on whole gauge orbits always pays an
exponent of at least `8 * β`, independently of the lag. -/
theorem rawChord_likelihood_le_exp_of_gaugeClosed {G : Set Cfg} (hG : GaugeClosed G)
    (hGn : G.Nonempty) (he : ∃ e : (S).Edge, (S).src e ≠ (S).dst e) (hβ : 0 ≤ β)
    {D : ℝ} (hD : ∀ U ∈ G, ∀ V ∈ G, edgeChordSum U V ≤ D) :
    Real.exp (-(4 * β * D)) ≤ Real.exp (-(8 * β)) := by
  obtain ⟨U, hU, V, hV, hUV⟩ := rawChord_ge_two_of_gaugeClosed hG hGn he
  have h := hUV.trans (hD U hU V hV)
  exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hβ (sub_nonneg.mpr h)])

/-- A gauge-invariant partition inside a host of orbit diameter at most
`κ/β` has a cutoff-uniform graph constant after conditioning the endpoint
pair on its return to the host. In the unconditioned graph the same constant
is multiplied by the actual return probability divided by the host mass. -/
theorem rectangleFlow_orbitCell_Poincare_physical
    (E : PrincipalEigenpair S β) (hβ : 0 < β)
    {a τ κ : ℝ} (ha : 0 < a) (hτ : 0 < τ)
    {ι : Type*} [Fintype ι] (A : ι → Set Cfg)
    (hA : ∀ i, MeasurableSet (A i)) (hAg : ∀ i, GaugeClosed (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hP : 0 < (groundStateMeasure E).real (⋃ i, A i))
    (hD : OrbitChordBound (⋃ i, A i) (κ / β)) (m : ι → ℝ) :
    let k := 2 * ⌈τ / (2 * a)⌉₊
    let π := groundStateMeasure E
    let G := ⋃ i, A i
    let P := π.real G
    let μ := (∑ i, π.real (A i) * m i) / P
    let η := Real.exp (-(4 * κ)) * rectangleFlow E k G G (MeasurableSet.iUnion hA) / P
    τ ≤ (k : ℝ) * a ∧ (k : ℝ) * a < τ + 2 * a ∧
    Real.exp (-(4 * κ)) * P ≤ η ∧
    η * (∑ i, π.real (A i) * (m i - μ)^2) ≤
      (1 / 2 : ℝ) * ∑ i, ∑ j, rectangleFlow E k (A i) (A j) (hA j) * (m i - m j)^2 := by
  intro k π G P μ η
  let M := ⌈τ / (2 * a)⌉₊
  have ha' : 0 < 2 * a := by positivity
  have harg := div_pos hτ ha'
  have hM : 0 < M := Nat.ceil_pos.mpr harg
  have hk : 0 < k := Nat.mul_pos (by decide) hM
  have htimes : (k : ℝ) * a = (M : ℝ) * (2 * a) := by
    dsimp [k, M]
    push_cast
    ring
  have hupper := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one harg.le) ha'
  rw [add_mul, div_mul_cancel₀ _ ha'.ne', one_mul] at hupper
  have hG : MeasurableSet G := MeasurableSet.iUnion hA
  have hGg : GaugeClosed G := by
    intro g U
    simp only [G, Set.mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, (hAg i g U).1 hi⟩, fun ⟨i, hi⟩ => ⟨i, (hAg i g U).2 hi⟩⟩
  have hκ : 4 * β * (κ / β) = 4 * κ := by field_simp
  have hret := sq_real_measure_le_rectangleFlow E M G hG
  change P ^ 2 ≤ rectangleFlow E k G G hG at hret
  refine ⟨by rw [htimes]; exact (div_le_iff₀ ha').mp (Nat.le_ceil _),
    htimes ▸ hupper, ?_, ?_⟩
  · apply (le_div_iff₀ hP).mpr
    have h := mul_le_mul_of_nonneg_left hret (Real.exp_nonneg (-(4 * κ)))
    simpa only [pow_two, mul_assoc] using h
  · apply rectangleFlow_weighted_mean_poincare E k A hA hdis hP m η
    intro i j
    have h := rectangleFlow_ge_of_orbit_cell hβ.le E hk hG (hA i) (hA j) hGg (hAg j)
      (Set.subset_iUnion A i) (Set.subset_iUnion A j) hP hD
    rw [hκ] at h
    convert h using 1
    · dsimp only [η, P, G, π]
      field_simp [hP.ne']

/-- An open neighborhood of a specified orbit, using the existing chord
geometry on representatives. -/
def orbitChordCap (W : Cfg) (ρ : ℝ) : Set Cfg :=
  {U | ∃ g : GaugeGroup S, edgeChordSum (gaugeAct S g U) W < ρ}

private theorem gaugeAct_inv_mul (g h : GaugeGroup S) (U : Cfg) :
    gaugeAct S (fun x => h x * (g x)⁻¹) (gaugeAct S g U) = gaugeAct S h U := by
  rw [← gaugeAct_mul]
  congr 1
  funext x
  group

/-- Open orbit neighborhoods are saturated under the exact Wilson spatial
gauge action. -/
theorem gaugeClosed_orbitChordCap (W : Cfg) (ρ : ℝ) : GaugeClosed (orbitChordCap W ρ) := by
  intro g U
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨fun x => h x * g x, by rwa [gaugeAct_mul]⟩
  · rintro ⟨h, hh⟩
    exact ⟨fun x => h x * (g x)⁻¹, by rwa [gaugeAct_inv_mul]⟩

theorem isOpen_orbitChordCap (W : Cfg) (ρ : ℝ) : IsOpen (orbitChordCap W ρ) := by
  let A (g : GaugeGroup S) : Set Cfg := {V | edgeChordSum (gaugeAct S g V) W < ρ}
  have hA (g : GaugeGroup S) : IsOpen (A g) := by
    have hc : Continuous (fun V : Cfg => (gaugeAct S g V, W)) :=
      (continuous_gaugeAct S g).prodMk continuous_const
    have hChord := (@continuous_edgeChordSum (spatialTorus3D L)).comp hc
    simpa only [A, Function.comp_def] using isOpen_lt hChord (continuous_const (y := ρ))
  have heq : orbitChordCap W ρ = ⋃ g, A g := by
    ext U
    simp only [orbitChordCap, Set.mem_setOf_eq, Set.mem_iUnion, A]
  exact heq.symm ▸ isOpen_iUnion hA

private theorem gaugeAct_edgeChordSum (g : GaugeGroup S) (U V : Cfg) :
    edgeChordSum (gaugeAct S g U) (gaugeAct S g V) = edgeChordSum U V := by
  change (∑ e, Real.sqrt (s3DistSq (gaugeAct S g U e) (gaugeAct S g V e))) =
    ∑ e, Real.sqrt (s3DistSq (U e) (V e))
  apply Finset.sum_congr rfl
  intro e _
  simp only [gaugeAct, s3DistSq_mul_right, s3DistSq_mul_left]

/-- Saturating a chord cap by gauge orbits preserves its diameter bound
in the aligned Wilson row comparison. -/
theorem orbitChordBound_orbitChordCap (W : Cfg) (ρ : ℝ) :
    OrbitChordBound (orbitChordCap W ρ) (2 * ρ) := by
  intro U hU V hV
  obtain ⟨g, hg⟩ := hU
  obtain ⟨h, hh⟩ := hV
  refine ⟨fun x => (h x)⁻¹ * g x, ?_⟩
  rw [← gaugeAct_edgeChordSum h]
  have hr : gaugeAct S h (gaugeAct S (fun x => (h x)⁻¹ * g x) U) = gaugeAct S g U := by
    rw [← gaugeAct_mul]
    congr 1
    funext x
    group
  rw [hr]
  linarith only [edgeChordSum_le_via (gaugeAct S h V) (gaugeAct S g U) W, hg, hh]

private theorem abelianToron_plaquette_eq_one (φ : Fin 3 → ℝ) (p : (S).Plaq) :
    plaqHolonomy S (flatConst (abelianToron L φ)) p = 1 := by
  let T := abelianToron L φ
  have hcomm (i j : Fin 3) : T i * T j * (T i)⁻¹ * (T j)⁻¹ = 1 := by
    rw [show T i * T j = T j * T i from abelianToron_comm φ i j]
    group
  rcases p with ⟨site, d⟩
  fin_cases d
  · exact hcomm 0 1
  · exact hcomm 1 2
  · exact hcomm 2 0

/-- Two positive cells of a transverse zero-mode readout lie in a tagged
Wilson orbit neighborhood. Their relative crossing estimate has a uniform
coefficient at every positive lag, including the physical lag. -/
theorem exists_tagged_orbitCap_transverse_crossing (E : PrincipalEigenpair S β)
    (hβ : 0 < β) {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε)
    (Q : Finset (S).Plaq) (n : ℕ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (φ : Fin 3 → ℝ) :
    let W : Cfg := flatConst (abelianToron L φ)
    let F (U : Cfg) := |toronDefect 0 (zeroModeFull n α U)|
    let G := orbitChordCap W (κ / (2 * β)) ∩ (badSliceSet Q ε)ᶜ
    ∃ δ > 0,
      let B := G ∩ {U | F U ≤ δ}
      let C := G ∩ {U | δ < F U}
      ∃ (hG : MeasurableSet G) (_hB : MeasurableSet B) (hC : MeasurableSet C),
        let π := groundStateMeasure E
        0 < π.real B ∧ 0 < π.real C ∧
        ∀ k : ℕ, 0 < k →
          Real.exp (-(4 * κ)) * (π.real B / π.real G) * (π.real C / π.real G) *
            rectangleFlow E k G G hG ≤ rectangleFlow E k B C hC := by
  intro W F G
  let ρ := κ / (2 * β)
  let O := orbitChordCap W ρ ∩ ⋂ q ∈ Q, {U : Cfg | 1 - halfReTr (plaqHolonomy S U q) < ε}
  let π := groundStateMeasure E
  have hρ : 0 < ρ := div_pos hκ (by positivity)
  have hWcap : W ∈ orbitChordCap W ρ := by
    refine ⟨fun _ => 1, ?_⟩
    have hW : gaugeAct S (fun _ => 1) W = W := by funext e; simp [gaugeAct]
    rwa [hW, edgeChordSum_self]
  have hWo : W ∈ O := by
    refine ⟨hWcap, ?_⟩
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    intro q _
    rw [abelianToron_plaquette_eq_one φ q, halfReTr_one, sub_self]
    exact hε
  have hO : IsOpen O := by
    apply (isOpen_orbitChordCap W ρ).inter
    apply isOpen_biInter_finset
    intro q _
    exact isOpen_lt (continuous_const.sub (continuous_halfReTr.comp (continuous_plaqHolonomy S q)))
      continuous_const
  have hOG : O ⊆ G := by
    intro U hU
    refine ⟨hU.1, ?_⟩
    intro hBad
    obtain ⟨q, hq, hBadq⟩ := hBad
    have hgood := Set.mem_iInter.mp (Set.mem_iInter.mp hU.2 q) hq
    exact (not_lt_of_ge (le_of_lt hgood)) hBadq
  have hF : Continuous F := ((continuous_toronDefect 0).comp (continuous_zeroModeFull n α)).abs
  have hF0 : F W = 0 := by simp only [F, W, toronDefect_zero_on_abelianToron, abs_zero]
  have hFnull : π {U | F U = 0} = 0 := by
    apply groundStateMeasure_absolutelyContinuous_sliceHaar E
    simpa only [F, abs_eq_zero] using sliceHaar_transverseDefect_zero_eq_zero (L := L) n hα
  have hFpos : ∃ U ∈ O, 0 < F U := by
    by_contra! h
    have hsub : O ⊆ {U | F U = 0} := fun U hU => le_antisymm (h U hU) (abs_nonneg _)
    exact (groundStateMeasure_open_pos E hO ⟨W, hWo⟩).ne' (measure_mono_null hsub hFnull)
  obtain ⟨U, hU, hFU⟩ := hFpos
  let δ := F U / 2
  have hδ : 0 < δ := half_pos hFU
  let B := G ∩ {V | F V ≤ δ}
  let C := G ∩ {V | δ < F V}
  have hG : MeasurableSet G :=
    (isOpen_orbitChordCap W ρ).measurableSet.inter (measurableSet_badSliceSet Q ε).compl
  have hB : MeasurableSet B := hG.inter (measurableSet_le hF.measurable measurable_const)
  have hC : MeasurableSet C := hG.inter (measurableSet_lt measurable_const hF.measurable)
  have hGin : GaugeClosed G := by
    intro g V
    exact and_congr (gaugeClosed_orbitChordCap W ρ g V) (gaugeClosed_goodSlice Q ε g V)
  have hCin : GaugeClosed C := by
    intro g V
    change (gaugeAct S g V ∈ G ∧ δ < F (gaugeAct S g V)) ↔ (V ∈ G ∧ δ < F V)
    exact and_congr (hGin g V) (by simp only [F, zeroModeFull_gaugeInvariant])
  have hD : OrbitChordBound G (κ / β) := by
    intro V hV Z hZ
    have h := orbitChordBound_orbitChordCap W ρ V hV.1 Z hZ.1
    simpa only [ρ, show 2 * (κ / (2 * β)) = κ / β by ring] using h
  have hpos (Y : Set Cfg) {J : Set Cfg} (hJ : IsOpen J) (hJn : J.Nonempty)
      (hs : J ⊆ Y) : 0 < π.real Y := by
    exact ENNReal.toReal_pos ((groundStateMeasure_open_pos E hJ hJn).trans_le (measure_mono hs)).ne'
      (measure_ne_top _ _)
  have hpB : 0 < π.real B := by
    apply hpos B (J := O ∩ {V : Cfg | F V < δ}) (hO.inter (isOpen_lt hF continuous_const))
    · refine ⟨W, hWo, ?_⟩
      change F W < δ
      rwa [hF0]
    · intro V hV
      exact ⟨hOG hV.1, (show F V < δ from hV.2).le⟩
  have hpC : 0 < π.real C := by
    apply hpos C (J := O ∩ {V : Cfg | δ < F V}) (hO.inter (isOpen_lt continuous_const hF))
    · refine ⟨U, hU, ?_⟩
      change δ < F U
      dsimp [δ]
      linarith
    · exact fun V hV => ⟨hOG hV.1, hV.2⟩
  have hpG : 0 < π.real G := hpos G hO ⟨W, hWo⟩ hOG
  refine ⟨δ, hδ, hG, hB, hC, hpB, hpC, fun k hk => ?_⟩
  have h := rectangleFlow_ge_of_orbit_cell hβ.le E hk hG hB hC hGin hCin
    Set.inter_subset_left Set.inter_subset_left hpG hD
  rwa [show 4 * β * (κ / β) = 4 * κ by field_simp] at h

#print axioms gaugeClosed_goodSlice
#print axioms doobIterate_le_of_orbit_chord
#print axioms rectangleFlow_ge_of_orbit_cell
#print axioms rectangleFlow_cross_orbit_row
#print axioms rawChord_likelihood_le_exp_of_gaugeClosed
#print axioms rectangleFlow_orbitCell_Poincare_physical
#print axioms orbitChordBound_orbitChordCap
#print axioms exists_tagged_orbitCap_transverse_crossing

end

end MathIR.YM.SU2WilsonOrbitCellCoercivity
