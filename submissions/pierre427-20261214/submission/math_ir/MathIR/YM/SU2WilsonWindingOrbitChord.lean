import MathIR.YM.SU2WilsonOrbitCellCoercivity
import MathIR.YM.SU2WilsonLowEnergyExteriorChessboard
import MathIR.YM.SU2WindingPolyakovTerminalDiagnosticBridge
import MathIR.YM.TwistedBoxFlat
import MathIR.YM.SU2WilsonLocalPlaqJumpMomentBridge

/-!
# Winding separation for orbit-aligned Wilson routes

The mean trace of all parallel spatial Wilson lines is controlled by
orbit-aligned link distance, with the transverse area normalization.
This locates the geometric cost of routes that use only small orbit
steps across different winding regions of the actual good-density event.
-/

set_option autoImplicit false

noncomputable section

namespace MathIR.YM.SU2WilsonWindingOrbitChord

open Set MeasureTheory Finset
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.SU2HaarWeylPushforward (halfReTr halfReTr_conj continuous_halfReTr)
open MathIR.YM.BridgeOneSoftModes
open MathIR.YM.SU2WilsonNestedBlockingInstantiation
open MathIR.YM.SU2WindingPolyakovTerminalDiagnostic (segProd_gaugeAct)
open MathIR.YM.SU2SlabLocalDensityRatio
open MathIR.YM.SU2WilsonOrbitCellCoercivity
open MathIR.YM.SU2WilsonLowEnergyExteriorChessboard
open MathIR.YM.SU2UnitaryTraceChessboardEscape (s3DistSq badSliceSet)
open MathIR.YM.SU2BlockedChessboardDyadicLink (sqrt_s3DistSq_mul_le s3DistSq_self s3DistSq_symm)
open MathIR.YM.R2ZeroModeH2TransverseBandBridge (groundStateMeasure_open_pos)
open scoped BigOperators

variable {L : ℕ} [NeZero L]

local notation "S" => spatialTorus3D L
local notation "Cfg" => SpatialConfig S

private theorem shiftSite_linePt (d : Fin 3) (u v : Fin L) (k : ℕ) :
    shiftSite (linePt d 0 u v) d k = linePt d (Fin.ofNat L k) u v := by
  fin_cases d <;> simp [shiftSite, linePt]

private theorem prod_range_eq_segProd (d : Fin 3) (u v : Fin L) (U : Cfg) (n : ℕ) :
    ((List.range n).map fun k : ℕ => U ((linePt d (Fin.ofNat L k) u v, d) : (spatialTorus3D L).Edge)).prod =
      segProd U (linePt d 0 u v) d n := by
  induction n with
  | zero => simp [segProd]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, segProd, shiftSite_linePt]
    simp

/-- The same ordered winding product as the spatial transfer construction. -/
theorem windingHol_eq_segProd (d : Fin 3) (u v : Fin L) (U : Cfg) :
    windingHol d u v U = segProd U (linePt d 0 u v) d L := by
  unfold windingHol
  rw [MathIR.YM.TwistedBoxFlat.map_finRange_eq_range]
  exact prod_range_eq_segProd d u v U L

/-- The half trace of every spatial winding line survives the gauge quotient. -/
theorem windingHalfTrace_gaugeAct (d : Fin 3) (u v : Fin L) (g : GaugeGroup S) (U : Cfg) :
    halfReTr (windingHol d u v (gaugeAct S g U)) = halfReTr (windingHol d u v U) := by
  rw [windingHol_eq_segProd, windingHol_eq_segProd, segProd_gaugeAct, shiftSite_linePt]
  have hL : Fin.ofNat L L = 0 := by apply Fin.ext; simp [Fin.ofNat]
  rw [hL, halfReTr_conj]

private theorem segProd_chord_le (d : Fin 3) (x : (spatialTorus3D L).Site) (U V : Cfg) (n : ℕ) :
    Real.sqrt (s3DistSq (segProd U x d n) (segProd V x d n)) ≤
      ∑ k ∈ range n, Real.sqrt (s3DistSq (U (shiftSite x d k, d)) (V (shiftSite x d k, d))) := by
  induction n with
  | zero => simp [segProd, s3DistSq_self]
  | succ n ih =>
    rw [segProd, segProd, sum_range_succ]
    exact (sqrt_s3DistSq_mul_le _ _ _ _).trans (add_le_add ih le_rfl)

private theorem windingHalfTrace_sub_le (d : Fin 3) (u v : Fin L) (U V : Cfg) :
    |halfReTr (windingHol d u v U) - halfReTr (windingHol d u v V)| ≤
      ∑ k : Fin L, Real.sqrt (s3DistSq (U (linePt d k u v, d)) (V (linePt d k u v, d))) := by
  have htrace := MathIR.YM.SU2WilsonLocalPlaqJumpMoment.abs_halfReTr_sub_le_su2Chord
    (windingHol d u v V) (windingHol d u v U)
  change _ ≤ Real.sqrt (s3DistSq (windingHol d u v U) (windingHol d u v V)) at htrace
  refine htrace.trans ?_
  rw [windingHol_eq_segProd, windingHol_eq_segProd]
  let f (k : ℕ) := Real.sqrt
    (s3DistSq (U (linePt d (Fin.ofNat L k) u v, d)) (V (linePt d (Fin.ofNat L k) u v, d)))
  have hfin (k : Fin L) : f k =
      Real.sqrt (s3DistSq (U (linePt d k u v, d)) (V (linePt d k u v, d))) := by
    have hk : Fin.ofNat L (k : ℕ) = k := by apply Fin.ext; exact Nat.mod_eq_of_lt k.isLt
    simp only [f, hk]
  simp only [← hfin]
  rw [Fin.sum_univ_eq_sum_range]
  simpa only [shiftSite_linePt, f] using segProd_chord_le d (linePt d 0 u v) U V L

/-- The real, gauge-invariant mean winding observable in one spatial
direction. The normalization is the number of transverse lines. -/
def meanWinding (d : Fin 3) (U : Cfg) : ℝ :=
  (∑ x : Fin L × Fin L, halfReTr (windingHol d x.1 x.2 U)) / (L : ℝ)^2

theorem meanWinding_gaugeAct (d : Fin 3) (g : GaugeGroup S) (U : Cfg) :
    meanWinding d (gaugeAct S g U) = meanWinding d U := by
  simp only [meanWinding, windingHalfTrace_gaugeAct]

theorem continuous_meanWinding (d : Fin 3) : Continuous (meanWinding d : Cfg → ℝ) := by
  unfold meanWinding
  exact (continuous_finsetSum _ fun x _ =>
    continuous_halfReTr.comp (continuous_windingHol d x.1 x.2)).div_const _

private theorem sum_winding_edges_le (d : Fin 3) (U V : Cfg) :
    (∑ x : Fin L × Fin L, ∑ k : Fin L,
      Real.sqrt (s3DistSq (U (linePt d k x.1 x.2, d)) (V (linePt d k x.1 x.2, d)))) ≤
      edgeChordSum U V := by
  let e (x : (Fin L × Fin L) × Fin L) : (spatialTorus3D L).Edge := (linePt d x.2 x.1.1 x.1.2, d)
  have hinj : Function.Injective e := by
    intro x y h
    have hsite := congrArg Prod.fst h
    rcases x with ⟨⟨u, v⟩, k⟩
    rcases y with ⟨⟨u', v'⟩, k'⟩
    fin_cases d <;> simpa [e, linePt, Prod.mk.injEq, and_assoc, and_comm, and_left_comm] using hsite
  let c (x : (spatialTorus3D L).Edge) := Real.sqrt (s3DistSq (U x) (V x))
  change (∑ x : Fin L × Fin L, ∑ k : Fin L, c (e (x, k))) ≤ ∑ x, c x
  rw [← Fintype.sum_prod_type (fun x => c (e x))]
  have hsum : (∑ x ∈ Finset.univ.image e, c x) = ∑ x, c (e x) :=
    Finset.sum_image (fun _ _ _ _ h => hinj h)
  rw [← hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => Real.sqrt_nonneg _)

/-- A single winding half-trace changes by at most the total link chord. -/
theorem abs_windingHalfTrace_sub_le_edgeChord (d : Fin 3) (u v : Fin L) (U V : Cfg) :
    |halfReTr (windingHol d u v U) - halfReTr (windingHol d u v V)| ≤ edgeChordSum U V := by
  let f (x : Fin L × Fin L) := ∑ k : Fin L,
    Real.sqrt (s3DistSq (U (linePt d k x.1 x.2, d)) (V (linePt d k x.1 x.2, d)))
  have hSingle : f (u,v) ≤ ∑ x, f x :=
    Finset.single_le_sum (f := f) (fun _ _ => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
      (Finset.mem_univ (u,v))
  have hTrace : |halfReTr (windingHol d u v U) - halfReTr (windingHol d u v V)| ≤ f (u,v) :=
    windingHalfTrace_sub_le d u v U V
  exact hTrace.trans (hSingle.trans (sum_winding_edges_le d U V))

/-- The transverse area times the change in winding trace is bounded by
the total chord displacement over the spatial links. -/
theorem area_mul_abs_meanWinding_sub_le (d : Fin 3) (U V : Cfg) :
    (L : ℝ)^2 * |meanWinding d U - meanWinding d V| ≤ edgeChordSum U V := by
  have hL : (0 : ℝ) < (L : ℝ) := by exact_mod_cast NeZero.pos L
  unfold meanWinding
  rw [← sub_div, abs_div, abs_of_pos (sq_pos_of_pos hL), mul_comm ((L : ℝ)^2), div_mul_cancel₀ _ (sq_pos_of_pos hL).ne',
    ← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_sum fun x _ => windingHalfTrace_sub_le d x.1 x.2 U V).trans
    (sum_winding_edges_le d U V)

/-- The area estimate applies after any gauge alignment, including the
alignment used in the Wilson orbit-cell flow comparison. -/
theorem area_mul_abs_meanWinding_sub_le_aligned (d : Fin 3) (U V : Cfg) (g : GaugeGroup S) :
    (L : ℝ)^2 * |meanWinding d U - meanWinding d V| ≤ edgeChordSum (gaugeAct S g U) V := by
  rw [← meanWinding_gaugeAct d g U]
  exact area_mul_abs_meanWinding_sub_le d _ _

/-- Any route using per-step aligned chord displacement at most `D`
can change the winding mean by at most its length times `D / L²`. -/
theorem route_area_mul_abs_meanWinding_sub_le (d : Fin 3) (U : ℕ → Cfg) {D : ℝ}
    (n : ℕ)
    (hsteps : ∀ i < n, ∃ g : GaugeGroup S, edgeChordSum (gaugeAct S g (U i)) (U (i + 1)) ≤ D) :
    (L : ℝ)^2 * |meanWinding d (U 0) - meanWinding d (U n)| ≤ n * D := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨g, hg⟩ := hsteps n (Nat.lt_succ_self n)
    have hstep := (area_mul_abs_meanWinding_sub_le_aligned d (U n) (U (n + 1)) g).trans hg
    have hadd : meanWinding d (U 0) - meanWinding d (U (n + 1)) =
        (meanWinding d (U 0) - meanWinding d (U n)) +
          (meanWinding d (U n) - meanWinding d (U (n + 1))) := by ring
    rw [hadd]
    calc
      _ ≤ (L : ℝ)^2 * (|meanWinding d (U 0) - meanWinding d (U n)| +
          |meanWinding d (U n) - meanWinding d (U (n + 1))|) :=
        mul_le_mul_of_nonneg_left (abs_add_le ..) (sq_nonneg _)
      _ ≤ (n + 1 : ℕ) * D := by
        rw [mul_add, Nat.cast_succ, add_mul, one_mul]
        exact add_le_add (ih fun i hi => hsteps i (Nat.lt_succ_of_lt hi)) hstep

theorem meanWinding_one (d : Fin 3) : meanWinding (L := L) d (fun _ => 1) = 1 := by
  have hseg (x : (spatialTorus3D L).Site) (n : ℕ) : segProd (L := L) (fun _ => 1) x d n = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [segProd, ih]
  have hW (u v : Fin L) : windingHol d u v (fun _ => 1) = 1 := by
    rw [windingHol_eq_segProd, hseg]
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  simp only [meanWinding, hW, halfReTr_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul]
  rw [← pow_two, div_self (sq_pos_of_pos hL).ne']

theorem meanWinding_centreFlip (d : Fin 3) (c : Fin L) (U : Cfg) :
    meanWinding d (flipOn (centreSet d c) U) = -meanWinding d U := by
  simp only [meanWinding, halfReTr_windingHol_centreFlip_same, Finset.sum_neg_distrib, neg_div]

/-- Open winding regions whose tagged plaquettes all have defect strictly below `ε`.
The two signs are realized by the trivial and center-flipped flat fields. -/
def windingEndpointRegion (d : Fin 3) (Q : Finset (spatialTorus3D L).Plaq) (ε : ℝ) (b : Bool) : Set Cfg :=
  {U | (1 / 2 : ℝ) < if b then meanWinding d U else -meanWinding d U} ∩
    ⋂ q ∈ Q, {U | 1 - halfReTr (plaqHolonomy S U q) < ε}

theorem isOpen_windingEndpointRegion
    (d : Fin 3) (Q : Finset (spatialTorus3D L).Plaq) (ε : ℝ) (b : Bool) :
    IsOpen (windingEndpointRegion d Q ε b) := by
  apply IsOpen.inter
  · cases b
    · exact isOpen_lt continuous_const (continuous_meanWinding d).neg
    · exact isOpen_lt continuous_const (continuous_meanWinding d)
  · apply isOpen_biInter_finset
    intro q _
    exact isOpen_lt
      (continuous_const.sub (continuous_halfReTr.comp (continuous_plaqHolonomy S q)))
      continuous_const

theorem gaugeAct_mem_windingEndpointRegion_iff
    (d : Fin 3) (Q : Finset (spatialTorus3D L).Plaq) (ε : ℝ) (b : Bool) (g : GaugeGroup S) (U : Cfg) :
    gaugeAct S g U ∈ windingEndpointRegion d Q ε b ↔ U ∈ windingEndpointRegion d Q ε b := by
  simp only [windingEndpointRegion, mem_inter_iff, mem_setOf_eq, mem_iInter,
    meanWinding_gaugeAct, halfReTr_plaqHolonomy_gauge_invariant]

/-- Both winding signs have positive mass in the same stationary Wilson measure. -/
theorem groundStateMeasure_windingEndpointRegion_pos {β : ℝ} (E : PrincipalEigenpair S β)
    (d : Fin 3) (Q : Finset (spatialTorus3D L).Plaq) {ε : ℝ} (hε : 0 < ε) (b : Bool) :
    0 < groundStateMeasure E (windingEndpointRegion d Q ε b) := by
  apply groundStateMeasure_open_pos E (isOpen_windingEndpointRegion d Q ε b)
  have hflat (q : (spatialTorus3D L).Plaq) : plaqHolonomy S (fun _ => 1) q = 1 := by simp [plaqHolonomy]
  cases b
  · refine ⟨flipOn (centreSet d 0) (fun _ => 1), ?_, ?_⟩
    · norm_num [meanWinding_centreFlip, meanWinding_one]
    · simp only [mem_iInter, mem_setOf_eq]
      intro q _
      rw [plaqHolonomy_flipOn (centreSet d 0) (centreSet_plaqEven d 0), hflat, halfReTr_one, sub_self]
      exact hε
  · refine ⟨fun _ => 1, ?_, ?_⟩
    · norm_num [meanWinding_one]
    · simp only [mem_iInter, mem_setOf_eq]
      intro q _
      rw [hflat, halfReTr_one, sub_self]
      exact hε

theorem windingEndpointRegion_subset_goodDensity {n : ℕ} [NeZero (2 * (2 * n))]
    (d : Fin 3) (Q : Finset (spatialTorus3D (2 * (2 * n))).Plaq)
    (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) (b : Bool) :
    windingEndpointRegion d Q ε b ⊆ (badPlaquetteDensitySet Q ε δ)ᶜ := by
  intro U hU
  have hall : ∀ q ∈ Q, 1 - halfReTr (plaqHolonomy (spatialTorus3D (2 * (2 * n))) U q) < ε := by
    simpa only [mem_iInter, mem_setOf_eq] using hU.2
  have hzero : badPlaquetteDensity Q ε U = 0 := by
    unfold badPlaquetteDensity
    suffices (∑ q ∈ Q, (badSliceSet {q} ε).indicator (fun _ => (1 : ℝ)) U) = 0 by
      rw [this, mul_zero]
    apply Finset.sum_eq_zero
    intro q hq
    apply Set.indicator_of_notMem
    simpa [badSliceSet] using (not_lt_of_ge (hall q hq).le)
  simpa [badPlaquetteDensitySet, hzero] using hδ

/-- The positive-mass endpoint sets can be used inside the actual
Wilson good-density event on a chessboard-compatible spatial torus. -/
theorem windingEndpointRegions_on_goodDensity {n : ℕ} [NeZero (2 * (2 * n))]
    {β : ℝ} (E : PrincipalEigenpair (spatialTorus3D (2 * (2 * n))) β)
    (d : Fin 3) (Q : Finset (spatialTorus3D (2 * (2 * n))).Plaq) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ b : Bool, (0 < groundStateMeasure E (windingEndpointRegion d Q ε b)) ∧
      windingEndpointRegion d Q ε b ⊆ (badPlaquetteDensitySet Q ε δ)ᶜ :=
  fun b => ⟨groundStateMeasure_windingEndpointRegion_pos E d Q hε b,
    windingEndpointRegion_subset_goodDensity d Q ε hδ b⟩

/-- Opposite winding regions inside the same good-density event require
more than `β * L² / κ` moves when each gauge-aligned step has chord at most `κ / β`. -/
theorem beta_mul_area_lt_route_count
    (d : Fin 3) (Q : Finset (spatialTorus3D L).Plaq) (ε : ℝ) (U : ℕ → Cfg) (n : ℕ) {β κ : ℝ}
    (hβ : 0 < β)
    (hsteps : ∀ i < n, ∃ g : GaugeGroup S, edgeChordSum (gaugeAct S g (U i)) (U (i + 1)) ≤ κ / β)
    (hstart : U 0 ∈ windingEndpointRegion d Q ε true)
    (hend : U n ∈ windingEndpointRegion d Q ε false) :
    β * (L : ℝ)^2 < n * κ := by
  have hp : 1 / 2 < meanWinding d (U 0) := hstart.1
  have hm : 1 / 2 < -meanWinding d (U n) := hend.1
  have hd : 1 < |meanWinding d (U 0) - meanWinding d (U n)| :=
    (show 1 < meanWinding d (U 0) - meanWinding d (U n) by linarith).trans_le (le_abs_self _)
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hr := (mul_lt_mul_of_pos_left hd (sq_pos_of_pos hL)).trans_le
    (route_area_mul_abs_meanWinding_sub_le d U n hsteps)
  rw [mul_one, ← mul_div_assoc] at hr
  simpa only [mul_comm ((L : ℝ)^2) β] using (lt_div_iff₀ hβ).mp hr

#print axioms area_mul_abs_meanWinding_sub_le_aligned
#print axioms route_area_mul_abs_meanWinding_sub_le
#print axioms groundStateMeasure_windingEndpointRegion_pos
#print axioms windingEndpointRegions_on_goodDensity
#print axioms beta_mul_area_lt_route_count

end MathIR.YM.SU2WilsonWindingOrbitChord
