import MathIR.YM.SU2WilsonWindingOrbitChord
import MathIR.YM.SU2WilsonPacketSlowModeExclusionBridge

/-!
# A stationary Wilson symmetry exchanging winding regions

The center seam exchanges the two good winding regions and preserves the
actual stationary measure. Its raw Wilson chord cost is exactly twice the
transverse area, fixing the scale of this explicit crossing.
-/

set_option autoImplicit false

noncomputable section

namespace MathIR.YM.SU2WilsonWindingCentreCrossing

open Set MeasureTheory Finset
open MathIR.Bridge.CompactGroupOSInstantiation (SU2Mat su2Torus)
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.SU2HaarWeylPushforward (halfReTr halfReTr_mem_Icc)
open MathIR.YM.SU2SlabLocalDensityRatio
open MathIR.YM.BridgeOneSoftModes
open MathIR.YM.R2ZeroModeCoordinate (flatConst abelianToron abelianToron_comm halfRe halfRe_su2Torus_pow)
open MathIR.YM.SU2WilsonNestedBlockingInstantiation (segProd)
open MathIR.YM.SU2WilsonWindingOrbitChord
open MathIR.YM.SU2WilsonPacketSlowModeExclusion (measurePreserving_groundStateMeasure_of_symm l2Inner_eq_zero_of_even_odd plaqPacket)
open MathIR.YM.SU2UnitaryTraceChessboardEscape (s3DistSq s3DistSq_mul_right s3DistSq_one_eq)
open MathIR.YM.SU2BlockedChessboardDyadicLink (s3DistSq_self s3DistSq_symm)

variable {L : ℕ} [NeZero L]
local notation "S" => spatialTorus3D L
local notation "Cfg" => SpatialConfig S

theorem measurePreserving_centreSeam {β : ℝ} (E : PrincipalEigenpair S β) (hβ : 0 ≤ β)
    (d : Fin 3) (c : Fin L) :
    MeasurePreserving (flipOn (centreSet d c)) (groundStateMeasure E) (groundStateMeasure E) := by
  have hH := measurePreserving_flipOn (centreSet d c)
  exact measurePreserving_groundStateMeasure_of_symm hβ E hH.measurable hH
    (wilsonTransferKernel_flipOn (centreSet d c) (centreSet_plaqEven d c) β)

theorem preimage_windingEndpointRegion_centreSeam
    (d : Fin 3) (c : Fin L) (Q : Finset (spatialTorus3D L).Plaq) (ε : ℝ) (b : Bool) :
    flipOn (centreSet d c) ⁻¹' windingEndpointRegion d Q ε b =
      windingEndpointRegion d Q ε (!b) := by
  ext U
  cases b <;> simp [windingEndpointRegion, meanWinding_centreFlip,
    plaqHolonomy_flipOn (centreSet d c) (centreSet_plaqEven d c)]

/-- The two winding endpoint regions have equal mass under the same Wilson law. -/
theorem groundStateMeasure_windingEndpointRegion_eq {β : ℝ} (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (d : Fin 3) (Q : Finset (spatialTorus3D L).Plaq) (ε : ℝ) :
    groundStateMeasure E (windingEndpointRegion d Q ε false) =
      groundStateMeasure E (windingEndpointRegion d Q ε true) := by
  have h := (measurePreserving_centreSeam E hβ d 0).measure_preimage
    (isOpen_windingEndpointRegion d Q ε true).measurableSet.nullMeasurableSet
  rwa [preimage_windingEndpointRegion_centreSeam] at h

private def seamEdgesEquiv (d : Fin 3) (c : Fin L) :
    Fin L × Fin L ≃ {e : (spatialTorus3D L).Edge // centreSet d c e} :=
  Equiv.ofBijective
    (fun x => ⟨(linePt d c x.1 x.2, d), ⟨rfl, coord_linePt d c x.1 x.2⟩⟩) (by
      constructor
      · intro x y h
        have hs := congrArg (fun e : (spatialTorus3D L).Edge => e.1) (congrArg Subtype.val h)
        rcases x with ⟨u, v⟩
        rcases y with ⟨u', v'⟩
        fin_cases d <;> simpa [linePt, Prod.mk.injEq] using hs
      · rintro ⟨⟨⟨x, y, z⟩, dir⟩, h⟩
        obtain ⟨hdir, hc⟩ := h
        change dir = d at hdir
        subst dir
        fin_cases d
        · exact ⟨(y, z), Subtype.ext (by simp [linePt, show c = x from hc.symm])⟩
        · exact ⟨(x, z), Subtype.ext (by simp [linePt, show c = y from hc.symm])⟩
        · exact ⟨(x, y), Subtype.ext (by simp [linePt, show c = z from hc.symm])⟩)

theorem edgeChordSum_centreSeam (d : Fin 3) (c : Fin L) (U : Cfg) :
    edgeChordSum U (flipOn (centreSet d c) U) = 2 * (L : ℝ)^2 := by
  have hterm (e : (spatialTorus3D L).Edge) :
      Real.sqrt (s3DistSq (U e) (flipOn (centreSet d c) U e)) =
        if centreSet d c e then 2 else 0 := by
    by_cases h : centreSet d c e
    · simp only [flipOn, if_pos h]
      have hd : s3DistSq (U e) (su2NegOne * U e) = s3DistSq su2NegOne 1 := by
        rw [s3DistSq_symm]
        simpa only [one_mul] using (s3DistSq_mul_right su2NegOne 1 (U e))
      rw [hd, s3DistSq_one_eq]
      have hz : halfReTr su2NegOne = -1 := by
        simpa only [mul_one, halfReTr_one] using halfReTr_su2NegOne_mul (1 : SU2Mat)
      rw [hz]
      norm_num
      convert Real.sqrt_sq (show 0 ≤ (2 : ℝ) by norm_num) using 1
      norm_num
    · simp [flipOn, h, s3DistSq_self]
  change (∑ e, Real.sqrt (s3DistSq (U e) (flipOn (centreSet d c) U e))) = _
  simp only [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc := Fintype.card_congr (seamEdgesEquiv d c)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype] at hc
  rw [← hc, Nat.cast_mul, pow_two, mul_comm]

/-- Bounded observable used for the center-parity selection rule. -/
def meanWindingObs (d : Fin 3) : BoundedMeasurableObs Cfg where
  toFun := meanWinding d
  measurable' := (continuous_meanWinding d).measurable
  bounded' := by
    refine ⟨1, fun U => ?_⟩
    have hL : (0 : ℝ) < (L : ℝ) := by exact_mod_cast NeZero.pos L
    unfold meanWinding
    rw [abs_div, abs_of_pos (sq_pos_of_pos hL), div_le_one₀ (sq_pos_of_pos hL)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin L × Fin L, (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ => abs_le.mpr (halfReTr_mem_Icc _)
      _ = _ := by simp [Fintype.card_prod, pow_two]

/-- Every center-even observable has zero stationary overlap with the winding mean. -/
theorem l2Inner_meanWinding_eq_zero_of_centreEven {β : ℝ} (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (d : Fin 3) (c : Fin L) (f : BoundedMeasurableObs Cfg)
    (hf : ∀ U, f (flipOn (centreSet d c) U) = f U) :
    l2Inner (groundStateMeasure E) f (meanWindingObs d) = 0 :=
  l2Inner_eq_zero_of_even_odd E (measurePreserving_centreSeam E hβ d c) f (meanWindingObs d)
    (Filter.Eventually.of_forall hf)
    (Filter.Eventually.of_forall (meanWinding_centreFlip d c))

theorem l2Inner_plaqPacket_meanWinding_eq_zero {β : ℝ} (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (d : Fin 3) (c : Fin L) (w : (spatialTorus3D L).Plaq → ℝ) :
    l2Inner (groundStateMeasure E) (plaqPacket S w) (meanWindingObs d) = 0 := by
  apply l2Inner_meanWinding_eq_zero_of_centreEven E hβ d c
  intro U
  change (∑ q, w q * halfReTr (plaqHolonomy S (flipOn (centreSet d c) U) q)) =
    ∑ q, w q * halfReTr (plaqHolonomy S U q)
  simp only [plaqHolonomy_flipOn (centreSet d c) (centreSet_plaqEven d c)]

/-- The winding readout recovers the cosine of the flat toron's holonomy angle. -/
theorem meanWinding_abelianToron (d : Fin 3) (φ : Fin 3 → ℝ) :
    meanWinding (L := L) d (flatConst (abelianToron L φ)) = Real.cos (φ d) := by
  have hseg (x : (spatialTorus3D L).Site) (m : ℕ) :
      segProd (flatConst (abelianToron L φ)) x d m = abelianToron L φ d ^ m := by
    induction m with
    | zero => simp [segProd]
    | succ m ih => simp [segProd, flatConst, ih, pow_succ]
  have hpow (U : SU2Mat) (m : ℕ) : (U ^ m).val = U.val ^ m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ, pow_succ]
      change (U ^ m).val * U.val = _
      rw [ih]
  have hline (u v : Fin L) :
      halfReTr (windingHol d u v (flatConst (abelianToron L φ))) = Real.cos (φ d) := by
    rw [windingHol_eq_segProd, hseg]
    unfold abelianToron
    change halfRe ((su2Torus (φ d / L) ^ L).val) = _
    rw [hpow, halfRe_su2Torus_pow]
    congr 1
    have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
    field_simp
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  simp only [meanWinding, hline, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  rw [← pow_two, mul_comm, mul_div_cancel_right₀ _ (sq_pos_of_pos hL).ne']

/-- Even after taking the absolute value to remove center parity, a
trivial field and a flat right-angle toron are at least a transverse
area apart in every gauge alignment. -/
theorem area_le_aligned_chord_flat_rightAngleToron (d : Fin 3) :
    ∃ V : Cfg, (∀ p, plaqHolonomy S V p = 1) ∧ meanWinding d V = 0 ∧
      ∀ g : GaugeGroup S, (L : ℝ)^2 ≤ edgeChordSum (gaugeAct S g (fun _ => 1)) V := by
  let φ : Fin 3 → ℝ := fun _ => Real.pi / 2
  let V : Cfg := flatConst (abelianToron L φ)
  have hflat (p : (spatialTorus3D L).Plaq) : plaqHolonomy S V p = 1 := by
    let a := abelianToron L φ
    have hcomm (i j : Fin 3) : a i * a j * (a i)⁻¹ * (a j)⁻¹ = 1 := by
      rw [show a i * a j = a j * a i from abelianToron_comm φ i j]
      group
    rcases p with ⟨x, o⟩
    fin_cases o
    · exact hcomm 0 1
    · exact hcomm 1 2
    · exact hcomm 2 0
  have hv : meanWinding d V = 0 := by
    change meanWinding (L := L) d (flatConst (abelianToron L φ)) = 0
    rw [meanWinding_abelianToron]
    exact Real.cos_pi_div_two
  refine ⟨V, hflat, hv, ?_⟩
  intro g
  simpa only [meanWinding_one, hv, sub_zero, abs_one, mul_one] using
    area_mul_abs_meanWinding_sub_le_aligned d (fun _ => 1) V g

#print axioms groundStateMeasure_windingEndpointRegion_eq
#print axioms edgeChordSum_centreSeam
#print axioms l2Inner_plaqPacket_meanWinding_eq_zero
#print axioms area_le_aligned_chord_flat_rightAngleToron

end MathIR.YM.SU2WilsonWindingCentreCrossing
