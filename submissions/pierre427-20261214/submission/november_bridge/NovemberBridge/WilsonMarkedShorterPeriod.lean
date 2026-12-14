import NovemberBridge.WilsonThermalTransitionWindow
import MathIR.YM.SU2PeriodicGlueballCanonicalMoments

/-!
# Shorter-period comparison of the marked Wilson thermal budget

Retain the low-energy incoming rows at the original period. The remaining
rows absorb an explicit exponential factor from the length removed from the
incoming arm. The shortened reference retains the mark and spatial slice.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.WilsonMarkedShorterPeriod

open ReflectedSlabTransferTrace
open WilsonThermalTransitionWindow

section Spectral

variable {ι : Type*} [DecidableEq ι] (D : SpectralPairData ι)

private theorem summable_excitedRows {p : ℕ} (hp : 2 ≤ p) (q : ℕ) :
    Summable (fun i => if i = D.i₀ then 0 else D.ρ i ^ p * D.exRow q i) :=
  D.summable_ite (fun i => mul_nonneg (D.pow_nonneg' i _) (D.exRow_nonneg q i))
    (((D.summable_pow hp).mul_right D.B).of_nonneg_of_le
      (fun i => mul_nonneg (D.pow_nonneg' i _) (D.exRow_nonneg q i))
      (fun i => mul_le_mul_of_nonneg_left (D.exRow_le q i) (D.pow_nonneg' i _)))

/-- Excited-to-excited marked mass whose incoming state has normalized
transfer value above `cap`. The outgoing arm is kept at the reference lag. -/
def lowIncoming (p q : ℕ) (cap : ℝ) : ℝ :=
  ∑' i, if i = D.i₀ then 0 else if cap < D.ρ i then D.ρ i ^ p * D.exRow q i else 0

/-- The incoming energy cut pays an exponential factor on the high-energy
rows and no extra mark bound. The power removed from the incoming arm is
accounted for on the same operator and with identical mark matrix elements. -/
theorem bss_le_lowIncoming_add_shorter {p : ℕ} (hp : 2 ≤ p) (q m : ℕ)
    {cap : ℝ} (hcap : 0 ≤ cap) :
    D.bss (p + m) q ≤ lowIncoming D (p + m) q cap + cap ^ m * D.bss p q := by
  let S (n : ℕ) (i : ι) := if i = D.i₀ then 0 else D.ρ i ^ n * D.exRow q i
  have hS : Summable (S (p + m)) := summable_excitedRows D (by omega) q
  have hR : Summable (S p) := summable_excitedRows D hp q
  have hLow : Summable (fun i => if i = D.i₀ then 0 else
      if cap < D.ρ i then D.ρ i ^ (p + m) * D.exRow q i else 0) := by
    apply hS.of_nonneg_of_le
    · intro i
      split_ifs
      · rfl
      · exact mul_nonneg (D.pow_nonneg' i _) (D.exRow_nonneg q i)
      · rfl
    · intro i
      by_cases hv : i = D.i₀
      · simp [S, hv]
      by_cases hi : cap < D.ρ i
      · simp [S, hv, hi]
      · simpa [S, hv, hi] using mul_nonneg (D.pow_nonneg' i (p + m)) (D.exRow_nonneg q i)
  unfold SpectralPairData.bss lowIncoming
  rw [← tsum_mul_left, ← Summable.tsum_add hLow (hR.mul_left (cap ^ m))]
  apply hS.tsum_le_tsum _ (hLow.add (hR.mul_left _))
  intro i
  by_cases hv : i = D.i₀
  · simp [S, hv]
  by_cases hi : cap < D.ρ i
  · simp only [S, if_neg hv, if_pos hi, le_add_iff_nonneg_right]
    exact mul_nonneg (pow_nonneg hcap _) (mul_nonneg (D.pow_nonneg' i _) (D.exRow_nonneg q i))
  · simp only [S, if_neg hv, if_neg hi, zero_add]
    rw [pow_add]
    calc
      _ ≤ (D.ρ i ^ p * cap ^ m) * D.exRow q i := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (D.ρ_nonneg i) (le_of_not_gt hi) m)
            (D.pow_nonneg' i _)) (D.exRow_nonneg q i)
      _ = _ := by ring

/-- Starting the incoming arm at the shorter length (p) also bounds the
excited part by the full marked partial partition sum at that length. -/
theorem bss_le_lowIncoming_add_shorter_marked {p : ℕ} (hp : 2 ≤ p) (q m : ℕ)
    {cap : ℝ} (hcap : 0 ≤ cap) :
    D.bss (p + m) q ≤ lowIncoming D (p + m) q cap + cap ^ m * D.numer p q := by
  refine (bss_le_lowIncoming_add_shorter D hp q m hcap).trans ?_
  have hshort : D.bss p q ≤ D.numer p q := by
    rw [D.numer_eq_blocks hp]
    linarith [D.vac_nonneg, D.b0s_nonneg q, D.bs0_nonneg p]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hshort (pow_nonneg hcap _)) _

/-- A verified gap at the chosen threshold empties the low marked block. -/
theorem lowIncoming_eq_zero_of_cap (p q : ℕ) {cap : ℝ}
    (h : ∀ i, i ≠ D.i₀ → D.ρ i ≤ cap) :
    lowIncoming D p q cap = 0 := by
  unfold lowIncoming
  have hz (i : ι) :
      (if i = D.i₀ then 0 else if cap < D.ρ i then D.ρ i ^ p * D.exRow q i else 0) = 0 := by
    by_cases hi : i = D.i₀
    · simp [hi]
    · simp [hi, not_lt_of_ge (h i hi)]
  simp only [hz, tsum_zero]

/-- With a verified transfer threshold the positive slow-transition window
has only high incoming rows. It is bounded by the same shortened mark,
with the original partition normalization. -/
theorem transitionWindow_le_shorter_marked {L p d m : ℕ} (hp : 2 ≤ p)
    (hlen : L - d = p + m) {Z : ℝ} (hZ : 0 ≤ Z) :
    transitionWindow D L d Z ≤ D.q ^ m * (D.numer p d / Z) := by
  have h := bss_le_lowIncoming_add_shorter_marked D hp d m D.q_nonneg
  rw [lowIncoming_eq_zero_of_cap D _ _ D.gap, zero_add] at h
  refine (transitionWindow_le_excitedBlock D (by omega) hZ).trans ?_
  rw [← mul_div_assoc, hlen]
  exact div_le_div_of_nonneg_right h hZ

end Spectral

section Wilson

variable (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}

/-- Low physical incoming energies of the same complex marked thermal
reference, measured with the original periodic partition. -/
def complexLowIncoming (F : ComplexSlabMark (NovSpatialTorus l) w) (d : ℕ) (cut : ℝ) : ℝ :=
  (lowIncoming (unitCapSpecData l hβ F.rePart F.re_gaugeInvariant)
      (l.val - 2 * w - d) d (Real.exp (-cut)) +
    lowIncoming (unitCapSpecData l hβ F.imPart F.im_gaugeInvariant)
      (l.val - 2 * w - d) d (Real.exp (-cut))) / normPartition l hβ l.val

/-- Shortened marked partial partition sum on the same spatial slice. The
normalizing partition remains at the original length. The two slab widths
and the outgoing separation are unchanged. -/
def complexShorterMarked (F : ComplexSlabMark (NovSpatialTorus l) w) (p d : ℕ) : ℝ :=
  ((unitCapSpecData l hβ F.rePart F.re_gaugeInvariant).numer p d +
    (unitCapSpecData l hβ F.imPart F.im_gaugeInvariant).numer p d) / normPartition l hβ l.val

/-- The thermal budget is bounded by a true low-energy incoming marked
weight plus the shortened marked partial partition sum. A lattice cutoff
of `a * E` pays `exp (-E * (a * m))`, with `m` removed time steps. -/
theorem complexThermalReference_le_lowIncoming_add_shorter (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {p d m : ℕ}
    (hp : 2 ≤ p) (hlen : l.val - 2 * w - d = p + m) (a E : ℝ) :
    complexThermalReference l hβ F d ≤ complexLowIncoming l hβ F d (a * E) +
      Real.exp (-E * (a * (m : ℝ))) * complexShorterMarked l hβ F p d := by
  have hRe := bss_le_lowIncoming_add_shorter_marked
    (unitCapSpecData l hβ F.rePart F.re_gaugeInvariant) hp d m
    (Real.exp_pos (-(a * E))).le
  have hIm := bss_le_lowIncoming_add_shorter_marked
    (unitCapSpecData l hβ F.imPart F.im_gaugeInvariant) hp d m
    (Real.exp_pos (-(a * E))).le
  obtain ⟨μ, hμ, hgap⟩ := exists_physTransferGap l hβ
  have hZ := one_le_normPartition l hβ F.rePart hl F.re_gaugeInvariant μ hμ.le hgap
  have hExp : Real.exp (-(a * E)) ^ m = Real.exp (-E * (a * (m : ℝ))) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h := add_le_add hRe hIm
  rw [hExp] at h
  unfold complexThermalReference complexLowIncoming complexShorterMarked
  rw [hlen, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by linarith [hZ])
  linarith [h, mul_add (Real.exp (-E * (a * (m : ℝ))))
    ((unitCapSpecData l hβ F.rePart F.re_gaugeInvariant).numer p d)
    ((unitCapSpecData l hβ F.imPart F.im_gaugeInvariant).numer p d)]

/-- The native periodic ray first difference now consumes the shortened
marked budget. No global transfer gap is a premise of this split. -/
theorem nativeComplexSlabRay_firstDiff_le_vac_add_shorter (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {p d m s r : ℕ}
    (hp : 2 ≤ p) (hlen : l.val - 2 * w - d = p + m) (hd : 1 ≤ d) (hr : 0 < r)
    (hL : 2 * w + (d + r * s) + s + 2 ≤ l.val) (a E : ℝ) :
    nativeComplexSlabRay l β F d s r - nativeComplexSlabRay l β F d s (r + 1) ≤
      complexVacuumLaunch l hβ F (d + r * s) -
        complexVacuumLaunch l hβ F (d + (r + 1) * s) +
        (complexLowIncoming l hβ F d (a * E) +
          Real.exp (-E * (a * (m : ℝ))) * complexShorterMarked l hβ F p d) / (r : ℝ) := by
  exact (nativeComplexSlabRay_firstDiff_le_vac_add_thermal l hβ hl F hd hr hL).trans
    (add_le_add_right (div_le_div_of_nonneg_right
      (complexThermalReference_le_lowIncoming_add_shorter l hβ hl F hp hlen a E)
      (Nat.cast_nonneg r)) _)

/-- If a physical gap is supplied below the chosen cutoff, the marked
low-incoming budget vanishes exactly at that cutoff. -/
theorem complexLowIncoming_eq_zero_of_gap (F : ComplexSlabMark (NovSpatialTorus l) w)
    (d : ℕ) {cut : ℝ} (hcut : 0 ≤ cut) (hgap : PhysTransferGap l hβ cut) :
    complexLowIncoming l hβ F d cut = 0 := by
  have h (M : BoundedSlabMark (NovSpatialTorus l) w)
      (hM : IsSlabGaugeInvariant (NovSpatialTorus l) M) :
      lowIncoming (unitCapSpecData l hβ M hM)
        (l.val - 2 * w - d) d (Real.exp (-cut)) = 0 := by
    apply lowIncoming_eq_zero_of_cap
    intro i hi
    exact (specData l hβ M hM cut hcut hgap).gap i hi
  simp only [complexLowIncoming, h F.rePart F.re_gaugeInvariant,
    h F.imPart F.im_gaugeInvariant, add_zero, zero_div]

/-- The normalized soft window has only excited rows when the cutoff
is at most the physical transfer gap. Shortening the incoming arm then
directly damps its entire mass. -/
theorem complexTransitionWindow_le_gap_shorter (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {a E : ℝ} (hμ : 0 ≤ a * E)
    (hgap : PhysTransferGap l hβ (a * E)) {p d m : ℕ}
    (hp : 2 ≤ p) (hlen : l.val - 2 * w - d = p + m) :
    complexTransitionWindow l hβ hμ hgap F d ≤
      Real.exp (-E * (a * (m : ℝ))) * complexShorterMarked l hβ F p d := by
  have hZ := one_le_normPartition l hβ F.rePart hl F.re_gaugeInvariant (a * E) hμ hgap
  have hnZ : 0 ≤ normPartition l hβ l.val := by linarith
  have hRe := transitionWindow_le_shorter_marked
    (specData l hβ F.rePart F.re_gaugeInvariant (a * E) hμ hgap)
    (L := l.val - 2 * w) hp hlen hnZ
  have hIm := transitionWindow_le_shorter_marked
    (specData l hβ F.imPart F.im_gaugeInvariant (a * E) hμ hgap)
    (L := l.val - 2 * w) hp hlen hnZ
  have hExp : Real.exp (-(a * E)) ^ m = Real.exp (-E * (a * (m : ℝ))) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h := add_le_add hRe hIm
  unfold complexTransitionWindow complexShorterMarked
  simp only [specData] at h
  rw [add_div, mul_add, ← hExp]
  exact h

/-- Insert an independently established physical gap into the signed
periodic first difference. The high thermal window is controlled by the
shortened marked budget directly, retaining the factor from the signed
increment and the normalized anchor on the original torus. -/
theorem nativeReflectedComplexSlabPair_firstDiff_le_gap_shorter (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {a E : ℝ} (hμ : 0 ≤ a * E)
    (hgap : PhysTransferGap l hβ (a * E)) {p d m k s : ℕ}
    (hp : 2 ≤ p) (hlen : l.val - 2 * w - d = p + m)
    (hd : 1 ≤ d) (hk : d ≤ k) (hL : 2 * w + k + s + 2 ≤ l.val) :
    nativeReflectedComplexSlabPair l β F k (by omega) -
      nativeReflectedComplexSlabPair l β F (k + s) (by omega) ≤
        Real.exp (-(a * E)) ^ (k - d) * nativeReflectedComplexSlabPair l β F d (by omega) +
        (1 - Real.exp (-(a * E)) ^ s) *
          (Real.exp (-E * (a * (m : ℝ))) * complexShorterMarked l hβ F p d) := by
  have hc : 0 ≤ 1 - Real.exp (-(a * E)) ^ s :=
    sub_nonneg.mpr (pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hμ)))
  have hW := complexTransitionWindow_le_gap_shorter l hβ hl F hμ hgap hp hlen
  refine (nativeReflectedComplexSlabPair_firstDiff_le_window l hβ hl F hμ hgap hd hk hL).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_left hW hc) _

end Wilson

/-- The literal reflected Wilson word obeys the shortened marked bound.
All time translates use the same mark and the original normalization. -/
theorem wilsonFamily_reflectedWord_firstDiff_le_vac_add_shorter
    {g : YangMills.GaugeGroup} (hg : g.core = NovSUtwo)
    (D : YM.Family g.core) (hD : D.Makes) (N p : ℕ) (hβ : 0 ≤ D.beta N p)
    {a w n : ℕ} (v : Fin n → D.book.Token)
    (x : Fin n → YM.Lattice.Site (D.side N p))
    (hfit : ∀ i, D.ref (v i).1 ≤ N)
    (hx : SeamDisjointWindow (D.side N p) a w)
    (hex : ∀ i, WindowEnclosesSlab (D.side N p) a w (x i)
      (stencilRadius (D.localSection (v i).1).stencil))
    {s r : ℕ} (hr : 0 < r)
    (hL : 2 * w + (2 * a + r * s) + s + 2 ≤ (D.side N p).val)
    {incoming removed : ℕ} (hp : 2 ≤ incoming)
    (hlen : (D.side N p).val - 2 * w - 2 * a = incoming + removed)
    (mesh E : ℝ) :
    let L := D.side N p
    let k (j : ℕ) : Fin L.val := ⟨j * s % L.val, Nat.mod_lt _ L.pos⟩
    let R (j : ℕ) :=
      ((YangMills.wilsonFamily D).finiteMoment N p
        (Fin.addCases (motive := fun _ => D.book.Token)
          (fun i => D.book.reflectedToken YM.timeAxis (v i.rev)) v)
        (Fin.addCases (motive := fun _ => YM.Lattice.Site L)
          (fun i => YangMills.Wilson.timeMirror (x i.rev))
          (fun i => x i + nativeTimeShift L (k j)))).re
    ∃ M : ComplexSlabMark (NovSpatialTorus L) w,
      (∀ j ≤ r + 1, R j = nativeComplexSlabRay L (D.beta N p) M (2 * a) s j) ∧
      R r - R (r + 1) ≤
        complexVacuumLaunch L hβ M (2 * a + r * s) -
          complexVacuumLaunch L hβ M (2 * a + (r + 1) * s) +
        (complexLowIncoming L hβ M (2 * a) (mesh * E) +
          Real.exp (-E * (mesh * (removed : ℝ))) * complexShorterMarked L hβ M incoming (2 * a)) /
          (r : ℝ) := by
  obtain ⟨M, hM, _⟩ :=
    wilsonFamily_reflectedWord_firstDiff_le_vac_add_reference hg D hD N p hβ v x hfit hx hex hr hL
  refine ⟨M, hM, ?_⟩
  rw [hM r (Nat.le_succ _), hM (r + 1) le_rfl]
  have ha := hx.a_pos
  exact nativeComplexSlabRay_firstDiff_le_vac_add_shorter (D.side N p) hβ
    (by omega) M hp hlen (by omega) hr hL mesh E

section StationaryLaunch

open MeasureTheory
open scoped RealInnerProductSpace
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap
open MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.YM.SU2PeriodicGlueballVacuumWindow
open MathIR.YM.SU2PeriodicGlueballCanonicalMoments
open MathIR.YM.BridgeTwoMarkedThermalToVacuum
open MathIR.YM.WilsonTimeMomentCertificate

variable (S : SpatialSlice) {β : ℝ} (E : PrincipalEigenpair S β) {m : ℕ}
  (M : BoundedSlabMark S (m + 1))

private def slabKernelBM : BoundedMeasurableKernel (SpatialConfig S) where
  toFun U V := slabMarkKernel S β M (U, V)
  measurable' := measurable_slabMarkKernel S β M
  bounded' := ⟨_, slabMarkKernel_abs_le_const S β M⟩

/-- Stationary launch observable obtained by applying the genuine marked
slab kernel to the ground-state function and undoing the ground-state and
transfer normalizations at the retained endpoint. -/
def slabStationaryLaunch : BoundedMeasurableObs (SpatialConfig S) :=
  (E.r0 ^ (m + 1))⁻¹ • (invPsi0 E *
    MathIR.YM.PhysicalWilsonTransferOperator.kernelOp (sliceHaar S) (slabKernelBM S (β := β) M) E.ψ0)

theorem slabStationaryLaunch_gaugeInvariant (hM : IsSlabGaugeInvariant S M) :
    IsGaugeInvariantObs S (slabStationaryLaunch S E M) := by
  have hψ : IsGaugeInvariantObs S E.ψ0 := by
    rw [(canonicalPrincipalEigenpair_unique S β E).2]
    exact canonicalPrincipalEigenpair_gaugeInvariant S β
  intro g U
  have hK (V : SpatialConfig S) :
      slabMarkKernel S β M (gaugeAct S g U, V) = slabMarkKernel S β M (U, V) := by
    have h1 : gaugeAct S (1 : GaugeGroup S) V = V := by
      funext e
      simp [gaugeAct]
    simpa only [h1] using slabMarkKernel_gauge_invariant S β M hM g (1 : GaugeGroup S) U V
  change (E.r0 ^ (m + 1))⁻¹ * ((E.ψ0 (gaugeAct S g U))⁻¹ *
    (∫ V, slabMarkKernel S β M (gaugeAct S g U, V) * E.ψ0 V ∂(sliceHaar S))) =
    (E.r0 ^ (m + 1))⁻¹ * ((E.ψ0 U)⁻¹ *
      (∫ V, slabMarkKernel S β M (U, V) * E.ψ0 V ∂(sliceHaar S)))
  rw [hψ g U]
  simp_rw [hK]

private theorem mulPhys_launch_eq_slab_normalized (hM : IsSlabGaugeInvariant S M) :
    sliceMulPhysOp S (slabStationaryLaunch S E M) (slabStationaryLaunch_gaugeInvariant S E M hM)
        (psi0Phys S E) =
      (E.r0 ^ (m + 1))⁻¹ • slabMarkPhysOp S β M hM (psi0Phys S E) := by
  apply Subtype.ext
  let f := slabStationaryLaunch S E M
  let c := (E.r0 ^ (m + 1))⁻¹
  let A := slabMarkOpL2 S β M (obsToL2 S E.ψ0)
  change sliceMulOpL2 S f (obsToL2 S E.ψ0) = c • A
  rw [sliceMulOpL2_obsToL2]
  apply Lp.ext
  have hA : ∀ᵐ U ∂(sliceHaar S), A U =
      ⟪kernelSlice (sliceHaar S) (slabMarkKernel S β M) (measurable_slabMarkKernel S β M)
        (mul_nonneg M.bound_nonneg (pow_nonneg (kernelCMax_pos S |β|).le _))
        (slabMarkKernel_abs_le_const S β M) U, obsToL2 S E.ψ0⟫ :=
    kernelOp_coeFn_ae (sliceHaar S) (slabMarkKernel S β M)
      (measurable_slabMarkKernel S β M)
      (mul_nonneg M.bound_nonneg (pow_nonneg (kernelCMax_pos S |β|).le _))
      (slabMarkKernel_abs_le_const S β M) (obsToL2 S E.ψ0)
  filter_upwards [obsToL2_coeFn_ae S (f * E.ψ0), Lp.coeFn_smul c A, hA] with U hU hs ha
  change (obsToL2 S (f * E.ψ0)) U = (c • A) U
  rw [hU, hs, Pi.smul_apply, ha, inner_kernelSlice_eq_integral]
  have hint : (∫ V, slabMarkKernel S β M (U, V) * (obsToL2 S E.ψ0) V ∂(sliceHaar S)) =
      ∫ V, slabMarkKernel S β M (U, V) * E.ψ0 V ∂(sliceHaar S) := by
    refine integral_congr_ae ?_
    filter_upwards [obsToL2_coeFn_ae S E.ψ0] with V hV using by rw [hV]
  rw [hint]
  change (c * ((E.ψ0 U)⁻¹ * (∫ V, slabMarkKernel S β M (U, V) * E.ψ0 V ∂(sliceHaar S)))) *
    E.ψ0 U = c * (∫ V, slabMarkKernel S β M (U, V) * E.ψ0 V ∂(sliceHaar S))
  field_simp [(E.ψ0_pos U).ne']

variable (l : ℕ+) (hβ : 0 ≤ β)

private theorem slabVacuumWeights_eq_sliceMulWeights
    (E : PrincipalEigenpair (NovSpatialTorus l) β)
    (M : BoundedSlabMark (NovSpatialTorus l) (m + 1))
    (hM : IsSlabGaugeInvariant (NovSpatialTorus l) M)
    (j : physPosIdx (NovSpatialTorus l) hβ) :
    normCoef l hβ M hM (topIdx l hβ) j =
      sliceMulWeights (NovSpatialTorus l) hβ (slabStationaryLaunch _ E M)
        (slabStationaryLaunch_gaugeInvariant _ E M hM) j
        (physZeroIdx (NovSpatialTorus l) hβ E) := by
  let S := NovSpatialTorus l
  let v := physEigenvec S hβ 0
  let A := slabMarkPhysOp S β M hM
  let B := sliceMulPhysOp S (slabStationaryLaunch S E M)
    (slabStationaryLaunch_gaugeInvariant S E M hM)
  have hr0 := (physEigenval_zero_eq_r0 S hβ E).1
  have hv : physTransferOpL2 S β v = E.r0 • v := by
    change physTransferOpL2 S β (physEigenvec S hβ 0) = _
    rw [(physTransferOpL2_spectral S hβ).2.2.2.1 0, hr0]
  have hv' := physTransferOpL2_r0_eigenspace_simple S hβ E v hv
  have hBA : B v = (E.r0 ^ (m + 1))⁻¹ • A v := by
    rw [hv', map_smul, map_smul, mulPhys_launch_eq_slab_normalized S E M hM, smul_comm]
  change ⟪physEigenvec S hβ j.1, A v⟫ ^ 2 / physEigenval S hβ 0 ^ (2 * (m + 1)) =
    ⟪physEigenvec S hβ j.1, B v⟫ ^ 2
  have hinner : ⟪physEigenvec S hβ j.1, (E.r0 ^ (m + 1))⁻¹ • A v⟫ =
      (E.r0 ^ (m + 1))⁻¹ * ⟪physEigenvec S hβ j.1, A v⟫ := by
    rw [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_right, ← Submodule.coe_inner]
  rw [hBA, hinner, hr0, mul_pow, inv_pow, ← pow_mul, Nat.mul_comm (m + 1) 2]
  ring

/-- The sum of the two real stationary autocorrelations of the launch
observable determined by the native complex mark. -/
def complexStationaryLaunchCorr (M : ComplexSlabMark (NovSpatialTorus l) (m + 1))
    (k : ℕ) : ℝ :=
  let E := canonicalPrincipalEigenpair (NovSpatialTorus l) β
  let f := slabStationaryLaunch _ E M.rePart
  let g := slabStationaryLaunch _ E M.imPart
  l2Inner (groundStateMeasure E) f ((doobMarkovOp E)^[k] f) +
    l2Inner (groundStateMeasure E) g ((doobMarkovOp E)^[k] g)

/-- The normalized vacuum-launch difference of a positive-width native
complex slab mark is the stationary Doob difference of its two real launch
observables, with the finite periodic partition kept explicitly. -/
theorem complexVacuumLaunch_sub_eq_stationary (M : ComplexSlabMark (NovSpatialTorus l) (m + 1))
    {k s : ℕ} (hk : 0 < k) :
    complexVacuumLaunch l hβ M k - complexVacuumLaunch l hβ M (k + s) =
      (complexStationaryLaunchCorr l (β := β) M k - complexStationaryLaunchCorr l (β := β) M (k + s)) /
        normPartition l hβ l.val := by
  let S := NovSpatialTorus l
  let E := canonicalPrincipalEigenpair S β
  have hReal (G : BoundedSlabMark S (m + 1)) (hG : IsSlabGaugeInvariant S G)
      (t : ℕ) (ht : 0 < t) :
      let D := unitCapSpecData l hβ G hG
      let f := slabStationaryLaunch S E G
      D.c D.i₀ D.i₀ + D.b0s t = l2Inner (groundStateMeasure E) f ((doobMarkovOp E)^[t] f) := by
    dsimp only
    let D := unitCapSpecData l hβ G hG
    let f := slabStationaryLaunch S E G
    change D.c D.i₀ D.i₀ + D.b0s t = _
    have hcol : D.inner t D.i₀ = D.c D.i₀ D.i₀ + D.b0s t := by
      unfold SpectralPairData.inner SpectralPairData.b0s
      rw [(D.summable_row_pow t D.i₀).tsum_eq_add_tsum_ite D.i₀, D.ρ_i₀, one_pow, one_mul]
    rw [← hcol, ← canonCorr_groundState_eq_doob,
      canonical_moment_eq_physical_vacuum_column S hβ E f
        (slabStationaryLaunch_gaugeInvariant S E G hG) t ht]
    unfold SpectralPairData.inner vac MathIR.YM.BridgeTwoMarkedThermalToVacuum.inner
    apply tsum_congr
    intro j
    change normEig l hβ j ^ t * normCoef l hβ G hG (topIdx l hβ) j =
      Real.exp (-((t : ℝ) * physExcitationEnergy S hβ E j)) *
        sliceMulWeights S hβ f (slabStationaryLaunch_gaugeInvariant S E G hG) j
          (physZeroIdx S hβ E)
    rw [slabVacuumWeights_eq_sliceMulWeights l hβ E G hG j, ← transferValue_pow,
      transferValue_eq_ratio, normEig, (physEigenval_zero_eq_r0 S hβ E).1]
  have hre := hReal M.rePart M.re_gaugeInvariant k hk
  have hre' := hReal M.rePart M.re_gaugeInvariant (k + s) (by omega)
  have him := hReal M.imPart M.im_gaugeInvariant k hk
  have him' := hReal M.imPart M.im_gaugeInvariant (k + s) (by omega)
  dsimp only [complexStationaryLaunchCorr, S, E] at hre hre' him him' ⊢
  unfold complexVacuumLaunch
  rw [← sub_div]
  congr 1
  linarith

open MathIR.YM.SU2SlabConfined4DBlocking (slabPathMeasure)

/-- The same quadratic form is a two-time moment on the concrete normalized
stationary Wilson path law. The time and the two launch observables agree
with those in the vacuum-column identification. -/
theorem complexStationaryLaunchCorr_eq_slabPath
    (M : ComplexSlabMark (NovSpatialTorus l) (m + 1)) (N : ℕ) (k : Fin (N + 1)) :
    letI : NeZero l.val := ⟨l.ne_zero⟩
    let E := canonicalPrincipalEigenpair (NovSpatialTorus l) β
    let f := slabStationaryLaunch _ E M.rePart
    let g := slabStationaryLaunch _ E M.imPart
    complexStationaryLaunchCorr l (β := β) M k.val =
      (∫ path, f (path 0) * f (path k) ∂slabPathMeasure E N) +
        ∫ path, g (path 0) * g (path k) ∂slabPathMeasure E N := by
  dsimp only [complexStationaryLaunchCorr]
  rw [← canonCorr_groundState_eq_doob, ← canonCorr_groundState_eq_doob,
    canonCorr_groundState_eq_slab, canonCorr_groundState_eq_slab]

/-- The literal finite reflected-word comparison with its vacuum term written
as the stationary Wilson quadratic form of the same positive-width mark.
Only the established low incoming and shortened marked terms enter the
remaining additive thermal error. -/
theorem wilsonFamily_reflectedWord_firstDiff_le_stationary_add_shorter
    {g : YangMills.GaugeGroup} (hg : g.core = NovSUtwo)
    (D : YM.Family g.core) (hD : D.Makes) (N p : ℕ) (hβ : 0 ≤ D.beta N p)
    {a m n : ℕ} (v : Fin n → D.book.Token)
    (x : Fin n → YM.Lattice.Site (D.side N p))
    (hfit : ∀ i, D.ref (v i).1 ≤ N)
    (hx : SeamDisjointWindow (D.side N p) a (m + 1))
    (hex : ∀ i, WindowEnclosesSlab (D.side N p) a (m + 1) (x i)
      (stencilRadius (D.localSection (v i).1).stencil))
    {s r : ℕ} (hr : 0 < r)
    (hL : 2 * (m + 1) + (2 * a + r * s) + s + 2 ≤ (D.side N p).val)
    {incoming removed : ℕ} (hp : 2 ≤ incoming)
    (hlen : (D.side N p).val - 2 * (m + 1) - 2 * a = incoming + removed)
    (mesh E : ℝ) :
    let L := D.side N p
    let k (j : ℕ) : Fin L.val := ⟨j * s % L.val, Nat.mod_lt _ L.pos⟩
    let R (j : ℕ) :=
      ((YangMills.wilsonFamily D).finiteMoment N p
        (Fin.addCases (motive := fun _ => D.book.Token)
          (fun i => D.book.reflectedToken YM.timeAxis (v i.rev)) v)
        (Fin.addCases (motive := fun _ => YM.Lattice.Site L)
          (fun i => YangMills.Wilson.timeMirror (x i.rev))
          (fun i => x i + nativeTimeShift L (k j)))).re
    ∃ M : ComplexSlabMark (NovSpatialTorus L) (m + 1),
      (∀ j ≤ r + 1, R j = nativeComplexSlabRay L (D.beta N p) M (2 * a) s j) ∧
      R r - R (r + 1) ≤
        (complexStationaryLaunchCorr L (β := D.beta N p) M (2 * a + r * s) -
          complexStationaryLaunchCorr L (β := D.beta N p) M (2 * a + (r + 1) * s)) /
          normPartition L hβ L.val +
        (complexLowIncoming L hβ M (2 * a) (mesh * E) +
          Real.exp (-E * (mesh * (removed : ℝ))) * complexShorterMarked L hβ M incoming (2 * a)) /
          (r : ℝ) := by
  obtain ⟨M, hM, hbound⟩ := wilsonFamily_reflectedWord_firstDiff_le_vac_add_shorter
    hg D hD N p hβ v x hfit hx hex hr hL hp hlen mesh E
  refine ⟨M, hM, ?_⟩
  have ha := hx.a_pos
  have hnext : 2 * a + (r + 1) * s = 2 * a + r * s + s := by
    rw [Nat.add_mul, one_mul, Nat.add_assoc]
  have hQ := complexVacuumLaunch_sub_eq_stationary (D.side N p) hβ M
    (k := 2 * a + r * s) (s := s) (by omega)
  rw [hnext, hQ] at hbound
  simpa only [hnext] using hbound

end StationaryLaunch

end NovemberBridge.WilsonMarkedShorterPeriod

#print axioms NovemberBridge.WilsonMarkedShorterPeriod.bss_le_lowIncoming_add_shorter
#print axioms NovemberBridge.WilsonMarkedShorterPeriod.nativeComplexSlabRay_firstDiff_le_vac_add_shorter

#print axioms NovemberBridge.WilsonMarkedShorterPeriod.wilsonFamily_reflectedWord_firstDiff_le_vac_add_shorter

#print axioms NovemberBridge.WilsonMarkedShorterPeriod.nativeReflectedComplexSlabPair_firstDiff_le_gap_shorter

#print axioms NovemberBridge.WilsonMarkedShorterPeriod.complexVacuumLaunch_sub_eq_stationary

#print axioms NovemberBridge.WilsonMarkedShorterPeriod.complexStationaryLaunchCorr_eq_slabPath

#print axioms NovemberBridge.WilsonMarkedShorterPeriod.wilsonFamily_reflectedWord_firstDiff_le_stationary_add_shorter
