import NovemberBridge.FamilyOMultiSliceWilsonTrace

/-!
# Periodic first differences for native reflected Wilson slabs

The positive-gap reflected trace yields a discrete convexity inequality before
any removal of the time seam or restriction to a vacuum column.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge

open MeasureTheory
open scoped RealInnerProductSpace
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.CanonicalSU2Wilson
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.YM.SU2PhysicalTransferEigenbasis

/-- The same reflected real mark at time zero and at time `w + d` on the native time axis. -/
def nativeReflectedSlabPair (l : ℕ+) (β : ℝ) {w : ℕ}
    (M : BoundedSlabMark (NovSpatialTorus l) w) (d : ℕ) (hd : w + d + w < l.val) : ℝ :=
  ∫ U, novTime3SlabMark l 0 (by omega) (reflectSlabMark (NovSpatialTorus l) M) U *
    novTime3SlabMark l (w + d) hd M U ∂(YM.Wilson.law NovSUtwo l β)

private def slabSpectralTerm (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β)
    (A : physSubspace S →L[ℝ] physSubspace S) (r d : ℕ)
    (i j : physPosIdx S hβ) : ℝ :=
  (physEigenval S hβ i.1 ^ r * physEigenval S hβ j.1 ^ d) *
    ⟪physEigenvec S hβ j.1, A (physEigenvec S hβ i.1)⟫ ^ 2

private theorem slabSpectralTerm_nonneg (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β)
    (A : physSubspace S →L[ℝ] physSubspace S) (r d : ℕ) (i j : physPosIdx S hβ) :
    0 ≤ slabSpectralTerm S hβ A r d i j := by
  unfold slabSpectralTerm
  exact mul_nonneg (mul_nonneg (pow_nonneg i.2.le _) (pow_nonneg j.2.le _)) (sq_nonneg _)

private theorem slabSpectralTerm_summable (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β)
    (A : physSubspace S →L[ℝ] physSubspace S) {r d : ℕ} (hr : 2 ≤ r) :
    (∀ i, Summable fun j => slabSpectralTerm S hβ A r d i j) ∧
      Summable fun i => ∑' j, slabSpectralTerm S hβ A r d i j := by
  let v := fun i : physPosIdx S hβ => physEigenvec S hβ i.1
  let e := fun i : physPosIdx S hβ => physEigenval S hβ i.1
  have hspec := physTransferOpL2_spectral S hβ
  have horth : Orthonormal ℝ v := hspec.2.2.2.2.1
  let K := physEigenval S hβ 0 ^ d
  have hK : 0 ≤ K := pow_nonneg (hspec.1 _) _
  have hpow (j : physPosIdx S hβ) : e j ^ d ≤ K :=
    pow_le_pow_left₀ j.2.le (hspec.2.2.1 (Nat.zero_le j.1)) _
  have hrow (i : physPosIdx S hβ) :
      Summable fun j : physPosIdx S hβ => e i ^ r * K * ⟪v j, A (v i)⟫ ^ 2 :=
    (by simpa only [Real.norm_eq_abs, sq_abs] using
      (horth.inner_products_summable (A (v i))).mul_left (e i ^ r * K))
  have hterm (i j : physPosIdx S hβ) : slabSpectralTerm S hβ A r d i j ≤
      e i ^ r * K * ⟪v j, A (v i)⟫ ^ 2 := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hpow j) (pow_nonneg i.2.le _)) (sq_nonneg _)
  have hsum (i : physPosIdx S hβ) : Summable fun j => slabSpectralTerm S hβ A r d i j :=
    (hrow i).of_nonneg_of_le (slabSpectralTerm_nonneg S hβ A r d i) (hterm i)
  refine ⟨hsum, ?_⟩
  haveI : NeZero r := ⟨by omega⟩
  have houter : Summable fun i : physPosIdx S hβ => e i ^ r :=
    (seamGauge_eq_tsum_physEigenval_pow S hβ r hr).1
  refine ((houter.mul_right K).mul_right (‖A‖ ^ 2)).of_nonneg_of_le
    (fun i => tsum_nonneg (slabSpectralTerm_nonneg S hβ A r d i)) (fun i => ?_)
  calc
    (∑' j, slabSpectralTerm S hβ A r d i j) ≤
        ∑' j, e i ^ r * K * ⟪v j, A (v i)⟫ ^ 2 :=
      (hsum i).tsum_le_tsum (hterm i) (hrow i)
    _ ≤ e i ^ r * K * ‖A (v i)‖ ^ 2 := by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs, sq_abs] using horth.tsum_inner_products_le (A (v i)))
        (mul_nonneg (pow_nonneg i.2.le _) hK)
    _ ≤ e i ^ r * K * ‖A‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (mul_nonneg (pow_nonneg i.2.le _) hK)
      simpa only [horth.1 i, mul_one] using A.le_opNorm (v i)

private theorem slabSpectralTerm_midpoint (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β)
    (A : physSubspace S →L[ℝ] physSubspace S) (r d s : ℕ) (i j : physPosIdx S hβ) :
    slabSpectralTerm S hβ A (r + s) (d + s) i j +
      slabSpectralTerm S hβ A (r + s) (d + s) i j ≤
    slabSpectralTerm S hβ A (r + 2 * s) d i j +
      slabSpectralTerm S hβ A r (d + 2 * s) i j := by
  unfold slabSpectralTerm
  rw [Nat.mul_comm 2 s]
  simp only [pow_add, pow_mul]
  have h := mul_nonneg
    (mul_nonneg (mul_nonneg (pow_nonneg i.2.le r) (pow_nonneg j.2.le d))
      (sq_nonneg ⟪physEigenvec S hβ j.1, A (physEigenvec S hβ i.1)⟫))
    (sq_nonneg (physEigenval S hβ i.1 ^ s - physEigenval S hβ j.1 ^ s))
  nlinarith only [h]

private theorem nativeReflectedSlabPair_eq_sum (l : ℕ+) (hl : 3 ≤ l.val)
    {β : ℝ} (hβ : 0 ≤ β) {w : ℕ} (M : BoundedSlabMark (NovSpatialTorus l) w)
    (hM : IsSlabGaugeInvariant (NovSpatialTorus l) M) {d : ℕ} (hd : 0 < d)
    (hfit : w + d + w < l.val) :
    let S := NovSpatialTorus l
    nativeReflectedSlabPair l β M d hfit =
      (∑' i, ∑' j, slabSpectralTerm S hβ (slabMarkPhysOp S β M hM)
        (l.val - (w + d + w)) d i j) /
      (∑' i : physPosIdx S hβ, physEigenval S hβ i.1 ^ l.val) := by
  let S := NovSpatialTorus l
  have h := novWilsonLaw_time3_reflectedTwoSlab_spectral_pos l hl hβ M hM
    (a₁ := 0) (a₂ := w + d) (by omega) hfit
  have hd' : w + d - w = d := by omega
  simpa only [nativeReflectedSlabPair, slabSpectralTerm, tsum_mul_left, mul_assoc,
    zero_add, Nat.sub_zero, hd'] using h

/-- Native periodic Wilson two-slab pairing satisfies a midpoint inequality for positive
forward gap and at least two steps of wrap gap at the largest forward displacement. -/
theorem nativeReflectedSlabPair_midpoint (l : ℕ+) (hl : 3 ≤ l.val)
    {β : ℝ} (hβ : 0 ≤ β) {w : ℕ} (M : BoundedSlabMark (NovSpatialTorus l) w)
    (hM : IsSlabGaugeInvariant (NovSpatialTorus l) M) {d s : ℕ} (hd : 0 < d)
    (hfit : w + (d + 2 * s) + w + 2 ≤ l.val) :
    nativeReflectedSlabPair l β M (d + s) (by omega) +
      nativeReflectedSlabPair l β M (d + s) (by omega) ≤
    nativeReflectedSlabPair l β M d (by omega) +
      nativeReflectedSlabPair l β M (d + 2 * s) (by omega) := by
  let S := NovSpatialTorus l
  let A := slabMarkPhysOp S β M hM
  let r := l.val - (w + (d + 2 * s) + w)
  let Z := ∑' i : physPosIdx S hβ, physEigenval S hβ i.1 ^ l.val
  have hm : l.val - (w + (d + s) + w) = r + s := by dsimp [r]; omega
  have he : l.val - (w + d + w) = r + 2 * s := by dsimp [r]; omega
  have hr : 2 ≤ r := by dsimp [r]; omega
  rw [nativeReflectedSlabPair_eq_sum l hl hβ M hM (by omega : 0 < d + s),
    nativeReflectedSlabPair_eq_sum l hl hβ M hM hd,
    nativeReflectedSlabPair_eq_sum l hl hβ M hM (by omega : 0 < d + 2 * s), hm, he,
    ← add_div, ← add_div]
  change ((∑' i, ∑' j, slabSpectralTerm S hβ A (r + s) (d + s) i j) +
    (∑' i, ∑' j, slabSpectralTerm S hβ A (r + s) (d + s) i j)) / Z ≤ _
  have hZ : 0 ≤ Z := tsum_nonneg fun i => pow_nonneg i.2.le _
  apply div_le_div_of_nonneg_right _ hZ
  have h₁ := slabSpectralTerm_summable S hβ A (d := d) (by omega : 2 ≤ r + 2 * s)
  have h₂ := slabSpectralTerm_summable S hβ A (d := d + s) (by omega : 2 ≤ r + s)
  have h₃ := slabSpectralTerm_summable S hβ A (d := d + 2 * s) hr
  rw [← h₂.2.tsum_add h₂.2, ← h₁.2.tsum_add h₃.2]
  apply (h₂.2.add h₂.2).tsum_le_tsum _ (h₁.2.add h₃.2)
  intro i
  rw [← (h₂.1 i).tsum_add (h₂.1 i),
    ← (h₁.1 i).tsum_add (h₃.1 i)]
  exact ((h₂.1 i).add (h₂.1 i)).tsum_le_tsum
    (slabSpectralTerm_midpoint S hβ A r d s i) ((h₁.1 i).add (h₃.1 i))

theorem nativeReflectedSlabPair_nonneg (l : ℕ+) (hl : 3 ≤ l.val)
    {β : ℝ} (hβ : 0 ≤ β) {w : ℕ} (M : BoundedSlabMark (NovSpatialTorus l) w)
    (hM : IsSlabGaugeInvariant (NovSpatialTorus l) M) {d : ℕ} (hd : 0 < d)
    (hfit : w + d + w < l.val) : 0 ≤ nativeReflectedSlabPair l β M d hfit := by
  rw [nativeReflectedSlabPair_eq_sum l hl hβ M hM hd]
  exact div_nonneg
    (tsum_nonneg fun i => tsum_nonneg (slabSpectralTerm_nonneg _ hβ _ _ _ i))
    (tsum_nonneg fun i => pow_nonneg i.2.le _)

private theorem scaled_firstDiff_le_start_sub_tail (F : ℕ → ℝ) (k : ℕ)
    (hm : ∀ j < k, F (j + 1) + F (j + 1) ≤ F j + F (j + 2)) :
    ((k : ℝ) + 1) * (F k - F (k + 1)) ≤ F 0 - F (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih fun j hj => hm j (Nat.lt_trans hj (Nat.lt_succ_self k))
    have hdiff : F (k + 1) - F (k + 2) ≤ F k - F (k + 1) := by
      linarith [hm k (Nat.lt_succ_self k)]
    have hdiff' := mul_le_mul_of_nonneg_left hdiff
      (by positivity : 0 ≤ (k : ℝ) + 1)
    push_cast
    linarith

/-- The signed first difference on a fixed reflected ray is bounded using the earliest
same-mark correlation. No norm or comparison with the vacuum law is needed. -/
theorem nativeReflectedSlabPair_firstDiff_le (l : ℕ+) (hl : 3 ≤ l.val)
    {β : ℝ} (hβ : 0 ≤ β) {w : ℕ} (M : BoundedSlabMark (NovSpatialTorus l) w)
    (hM : IsSlabGaugeInvariant (NovSpatialTorus l) M) {d : ℕ} (hd : 0 < d)
    (s k : ℕ) (hfit : w + (d + (k + 1) * s) + w + 2 ≤ l.val) :
    ((k : ℝ) + 1) *
      (nativeReflectedSlabPair l β M (d + k * s)
          (by
            have hks : k * s ≤ (k + 1) * s := Nat.mul_le_mul_right s (Nat.le_succ k)
            omega) -
        nativeReflectedSlabPair l β M (d + (k + 1) * s) (by omega)) ≤
      nativeReflectedSlabPair l β M d
        (by have := Nat.zero_le ((k + 1) * s); omega) := by
  let F (j : ℕ) : ℝ :=
    if hj : w + (d + j * s) + w < l.val then
      nativeReflectedSlabPair l β M (d + j * s) hj else 0
  have hbound (j : ℕ) (hj : j ≤ k + 1) : w + (d + j * s) + w + 2 ≤ l.val := by
    have := Nat.mul_le_mul_right s hj
    omega
  have hF (j : ℕ) (hj : j ≤ k + 1) :
      F j = nativeReflectedSlabPair l β M (d + j * s)
        (by have := hbound j hj; omega) :=
    dif_pos (by have := hbound j hj; omega)
  have hmid (j : ℕ) (hj : j < k) :
      F (j + 1) + F (j + 1) ≤ F j + F (j + 2) := by
    rw [hF (j + 1) (by omega), hF j (by omega), hF (j + 2) (by omega)]
    have h := hbound (j + 2) (by omega)
    simp only [Nat.add_mul, Nat.one_mul] at h ⊢
    have h' := nativeReflectedSlabPair_midpoint l hl hβ M hM
      (d := d + j * s) (s := s) (by omega) (by omega)
    simpa only [Nat.add_assoc] using h'
  have hlast : 0 ≤ F (k + 1) := by
    rw [hF (k + 1) le_rfl]
    exact nativeReflectedSlabPair_nonneg l hl hβ M hM (by omega) _
  have h := (scaled_firstDiff_le_start_sub_tail F k hmid).trans (sub_le_self _ hlast)
  rw [hF k (by omega), hF (k + 1) le_rfl, hF 0 (by omega)] at h
  simpa only [Nat.zero_mul, Nat.add_zero] using h

/-- Literal native two-point expectation of the same spatial `xy` plaquette at two times. -/
def nativeSpatialPlaquettePair (l : ℕ+) (β : ℝ) (x : (NovSpatialTorus l).Site)
    (d : ℕ) (hd : d < l.val) : ℝ :=
  ∫ U, novTime3SliceMark l ⟨0, l.pos⟩ (spatialPlaqMark l x) U *
    novTime3SliceMark l ⟨d, hd⟩ (spatialPlaqMark l x) U ∂(YM.Wilson.law NovSUtwo l β)

private theorem nativeReflectedSlabPair_spatialPlaquette (l : ℕ+) (β : ℝ)
    (x : (NovSpatialTorus l).Site) (d : ℕ) (hd : d < l.val) :
    nativeReflectedSlabPair l β (singleSliceToSlabMark (spatialPlaqMark l x)) d
      (by simpa only [Nat.zero_add, Nat.add_zero] using hd) =
      nativeSpatialPlaquettePair l β x d hd := by
  have hrev : reflectSlabMark (NovSpatialTorus l)
      (singleSliceToSlabMark (spatialPlaqMark l x)) = singleSliceToSlabMark (spatialPlaqMark l x) :=
    rfl
  unfold nativeReflectedSlabPair nativeSpatialPlaquettePair
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only [hrev, Nat.zero_add]
  rw [novTime3SlabMark_singleSliceToSlabMark l 0 l.pos,
    novTime3SlabMark_singleSliceToSlabMark l d hd]

/-- The finite signed-difference bound for the actual native spatial plaquette channel. -/
theorem nativeSpatialPlaquettePair_firstDiff_le (l : ℕ+) (hl : 3 ≤ l.val)
    {β : ℝ} (hβ : 0 ≤ β) (x : (NovSpatialTorus l).Site)
    {d : ℕ} (hd : 0 < d) (s k : ℕ) (hfit : d + (k + 1) * s + 2 ≤ l.val) :
    ((k : ℝ) + 1) *
      (nativeSpatialPlaquettePair l β x (d + k * s)
          (by
            have hks : k * s ≤ (k + 1) * s := Nat.mul_le_mul_right s (Nat.le_succ k)
            omega) -
        nativeSpatialPlaquettePair l β x (d + (k + 1) * s) (by omega)) ≤
      nativeSpatialPlaquettePair l β x d (by omega) := by
  have h := nativeReflectedSlabPair_firstDiff_le l hl hβ
    (singleSliceToSlabMark (spatialPlaqMark l x))
    (singleSliceToSlabMark_gaugeInvariant _ (spatialPlaqMark_gaugeInvariant l x))
    hd s k (by simpa only [Nat.zero_add, Nat.add_zero] using hfit)
  rw [nativeReflectedSlabPair_spatialPlaquette l β x (d + k * s)
      (by
        have hks : k * s ≤ (k + 1) * s := Nat.mul_le_mul_right s (Nat.le_succ k)
        omega),
    nativeReflectedSlabPair_spatialPlaquette l β x (d + (k + 1) * s) (by omega),
    nativeReflectedSlabPair_spatialPlaquette l β x d (by omega)] at h
  exact h

/-- Real part of the actual native periodic pairing with the OS adjoint of a complex mark. -/
def nativeReflectedComplexSlabPair (l : ℕ+) (β : ℝ) {w : ℕ}
    (M : ComplexSlabMark (NovSpatialTorus l) w) (d : ℕ) (hd : w + d + w < l.val) : ℝ :=
  (∫ U, novTime3ComplexSlabMark l 0 (by omega) (reflectComplexSlabMark (NovSpatialTorus l) M) U *
    novTime3ComplexSlabMark l (w + d) hd M U ∂(YM.Wilson.law NovSUtwo l β)).re

private theorem measurable_real_slabs (l : ℕ+) {a w : ℕ} (ha : a + w < l.val)
    (M : BoundedSlabMark (NovSpatialTorus l) w)
    (hM : IsSlabGaugeInvariant (NovSpatialTorus l) M) :
    Measurable (novTime3SlabMark l a ha M) :=
  ((SlabChain.single M hM).measurable_evalNov l a (by simpa [SlabChain.span] using ha)).comp
    (permCfgEquiv timeAxisPerm l).measurable

private theorem measurable_complex_slabs (l : ℕ+) {a w : ℕ} (ha : a + w < l.val)
    (M : ComplexSlabMark (NovSpatialTorus l) w) :
    Measurable (novTime3ComplexSlabMark l a ha M) := by
  have heq : novTime3ComplexSlabMark l a ha M = fun U =>
      (novTime3SlabMark l a ha M.rePart U : ℂ) +
        (novTime3SlabMark l a ha M.imPart U : ℂ) * Complex.I := by
    funext U
    apply Complex.ext <;> simp [novTime3ComplexSlabMark]
  rw [heq]
  exact (Complex.continuous_ofReal.measurable.comp
    (measurable_real_slabs l ha M.rePart M.re_gaugeInvariant)).add
    ((Complex.continuous_ofReal.measurable.comp
      (measurable_real_slabs l ha M.imPart M.im_gaugeInvariant)).mul measurable_const)

private theorem native_real_pair_integrable (l : ℕ+) (β : ℝ) {w d : ℕ}
    (M : BoundedSlabMark (NovSpatialTorus l) w)
    (hM : IsSlabGaugeInvariant (NovSpatialTorus l) M) (hd : w + d + w < l.val) :
    Integrable (fun U => novTime3SlabMark l 0 (by omega) (reflectSlabMark (NovSpatialTorus l) M) U *
      novTime3SlabMark l (w + d) hd M U) (YM.Wilson.law NovSUtwo l β) := by
  refine Integrable.of_bound ((measurable_real_slabs l (by omega)
    (reflectSlabMark (NovSpatialTorus l) M) hM.reflect).mul
    (measurable_real_slabs l hd M hM)).aestronglyMeasurable (M.bound * M.bound)
    (Filter.Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul ((reflectSlabMark (NovSpatialTorus l) M).abs_le _ _)
    (M.abs_le _ _) (abs_nonneg _) M.bound_nonneg

/-- The real periodic OS pairing of a complex mark is the sum of the two real
reflected pairings in the same Wilson ensemble. -/
theorem nativeReflectedComplexSlabPair_eq_add (l : ℕ+) (β : ℝ) {w : ℕ}
    (M : ComplexSlabMark (NovSpatialTorus l) w) (d : ℕ) (hd : w + d + w < l.val) :
    nativeReflectedComplexSlabPair l β M d hd =
      nativeReflectedSlabPair l β M.rePart d hd + nativeReflectedSlabPair l β M.imPart d hd := by
  let Mstar := reflectComplexSlabMark (NovSpatialTorus l) M
  have hnorm {a : ℕ} (ha : a + w < l.val) (B : ComplexSlabMark (NovSpatialTorus l) w)
      (U : YM.Wilson.Config NovSUtwo l) :
      ‖novTime3ComplexSlabMark l a ha B U‖ ≤ B.rePart.bound + B.imPart.bound :=
    (Complex.norm_le_abs_re_add_abs_im _).trans
      (add_le_add (B.rePart.abs_le _ _) (B.imPart.abs_le _ _))
  have hint : Integrable (fun U => novTime3ComplexSlabMark l 0 (by omega) Mstar U *
      novTime3ComplexSlabMark l (w + d) hd M U) (YM.Wilson.law NovSUtwo l β) := by
    refine Integrable.of_bound ((measurable_complex_slabs l (by omega) Mstar).mul
      (measurable_complex_slabs l hd M)).aestronglyMeasurable
      ((Mstar.rePart.bound + Mstar.imPart.bound) * (M.rePart.bound + M.imPart.bound))
      (Filter.Eventually.of_forall fun U => ?_)
    rw [norm_mul]
    exact mul_le_mul (hnorm (by omega) Mstar U) (hnorm hd M U) (norm_nonneg _)
      (add_nonneg Mstar.rePart.bound_nonneg Mstar.imPart.bound_nonneg)
  have hRe : (∫ U, novTime3ComplexSlabMark l 0 (by omega) Mstar U *
      novTime3ComplexSlabMark l (w + d) hd M U ∂(YM.Wilson.law NovSUtwo l β)).re =
      ∫ U, (novTime3ComplexSlabMark l 0 (by omega) Mstar U *
        novTime3ComplexSlabMark l (w + d) hd M U).re ∂(YM.Wilson.law NovSUtwo l β) :=
    (Complex.reCLM.integral_comp_comm hint).symm
  unfold nativeReflectedComplexSlabPair nativeReflectedSlabPair
  rw [hRe]
  rw [← integral_add (native_real_pair_integrable l β M.rePart M.re_gaugeInvariant hd)
    (native_real_pair_integrable l β M.imPart M.im_gaugeInvariant hd)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only [Complex.mul_re, novTime3ComplexSlabMark, Mstar, reflectComplexSlabMark,
    novTime3SlabMark, novSlabMark, negSlabMark, neg_mul, sub_neg_eq_add]

/-- An all-coupling first-difference bound for the native complex OS pairing. -/
theorem nativeReflectedComplexSlabPair_firstDiff_le (l : ℕ+) (hl : 3 ≤ l.val)
    {β : ℝ} (hβ : 0 ≤ β) {w : ℕ} (M : ComplexSlabMark (NovSpatialTorus l) w)
    {d : ℕ} (hd : 0 < d) (s k : ℕ) (hfit : w + (d + (k + 1) * s) + w + 2 ≤ l.val) :
    ((k : ℝ) + 1) *
      (nativeReflectedComplexSlabPair l β M (d + k * s)
          (by
            have hks : k * s ≤ (k + 1) * s := Nat.mul_le_mul_right s (Nat.le_succ k)
            omega) -
        nativeReflectedComplexSlabPair l β M (d + (k + 1) * s) (by omega)) ≤
      nativeReflectedComplexSlabPair l β M d (by have := Nat.zero_le ((k + 1) * s); omega) := by
  simp only [nativeReflectedComplexSlabPair_eq_add]
  have hre := nativeReflectedSlabPair_firstDiff_le l hl hβ M.rePart M.re_gaugeInvariant hd s k hfit
  have him := nativeReflectedSlabPair_firstDiff_le l hl hβ M.imPart M.im_gaugeInvariant hd s k hfit
  nlinarith only [hre, him]

#print axioms nativeReflectedComplexSlabPair_eq_add
#print axioms nativeReflectedComplexSlabPair_firstDiff_le

#print axioms nativeReflectedSlabPair_midpoint
#print axioms nativeReflectedSlabPair_firstDiff_le
#print axioms nativeSpatialPlaquettePair_firstDiff_le

end NovemberBridge
