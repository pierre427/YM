import Mathlib.Algebra.QuadraticDiscriminant
import NovemberBridge.WightmanGapCriterion
import YangMills.WilsonProof.PublicView
import YM.EveryPhase.Extension
import YM.EveryPhase.Projection
import YM.Heat.Imaginary

/-!
# Laplace data and the selected November chamber

The pinned November attachment identifies the actual Wightman spectral data with
the heat Gram of its selected Osterwalder–Schrader chamber. Future word vectors
have the exact reflected and translated Gram from the selected table. This
identification supplies the continuum target for the lattice matching.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge

open Filter MeasureTheory Set
open scoped BigOperators ComplexOrder InnerProductSpace NNReal Topology

variable {G : YM.Gauge} {L : YM.Register G} {S T : YM.Table L}

/-- The shifted heat Gram uses the same diagonal spectral measure as the
public Wightman theory. -/
theorem laplace_eq_selected_heat_pairing {V : YM.OS.Chamber T YM.timeAxis}
    {F : YM.Boundary.Wightman S} {U : F.operators.H →L[ℂ] V.H}
    {W : YM.Boundary.Surface S} {R : S.Rotation} {h : S.RealSpin}
    (a : YM.Next.BOUNDARY.Attachment F V U)
    (hCore : YM.Next.BOUNDARY.FieldCore W R h F)
    (x : F.operators.H) (s : ℝ≥0) :
    (laplace (YangMills.view F) x (s : ℝ) : ℂ) =
      inner ℂ (U x) (V.flow.E s (U x)) := by
  have hIntegral :
      laplace (YangMills.view F) x (s : ℝ) =
        ∫ p, YM.EveryPhase.boltz s p ∂F.momentum.diagonal x := by
    unfold laplace energyMeasure
    rw [integral_map measurable_time.aemeasurable]
    · simp only [YangMills.view, YangMills.time, YM.EveryPhase.boltz,
        YangMills.timeAxis, YM.timeAxis, neg_mul]
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).aestronglyMeasurable
  rw [hIntegral, a.measures hCore]
  exact (YM.EveryPhase.boltzmann V.flow (U x) s).symm

/-- A shifted generator pairing is a reflection pairing in the chamber table,
using the original token involution. -/
theorem selected_heat_pairing {V : YM.OS.Chamber T YM.timeAxis}
    (u v : YM.OS.Future L YM.timeAxis) (s : ℝ≥0) :
    inner ℂ (V.GNS.plant u) (V.flow.E s (V.GNS.plant v)) =
      T.gram YM.timeAxis u.val (YM.OS.travel v s).val := by
  rw [← V.atBirth, V.GNS.measure]

/-- The quadratic Gram of any finite packet expands into the actual
translated pairings of its constituent words. -/
theorem selected_heat_packet_pairing {V : YM.OS.Chamber T YM.timeAxis}
    {ι : Type*} [Fintype ι] (w : ι → YM.OS.Future L YM.timeAxis)
    (c : ι → ℂ) (s : ℝ≥0) :
    inner ℂ (∑ i, c i • V.GNS.plant (w i)) (V.flow.E s (∑ j, c j • V.GNS.plant (w j))) =
      ∑ i, ∑ j, star (c i) * c j * T.gram YM.timeAxis (w i).val (YM.OS.travel (w j) s).val := by
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    selected_heat_pairing, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [← mul_assoc, mul_comm (c _), starRingEnd_apply]

private theorem finalFieldCore {g : YM.Gauge} {C : YM.Family g}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S) :
    YM.Next.BOUNDARY.FieldCore F.A.world F.sector.turns F.room.kernel.spin F.action :=
  let qt := F.realization.qt
  ⟨qt.induced, qt.letters, qt.total, qt.adj, qt.meets, qt.localPairs, qt.faithful,
    qt.covariance, qt.spectral, qt.forward⟩

/-- The actor and chamber specified by Final have the surjective attachment
from the pinned reconstruction. Its public view is the Wightman theory
used by the November hierarchy. -/
theorem final_selected_heat {g : YM.Gauge} {C : YM.Family g}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S) :
    ∃ U : F.action.operators.H →L[ℂ] F.α.leaps.H,
      Function.Surjective U ∧
      YM.Next.BOUNDARY.Attachment F.action F.α.leaps U ∧
      ∀ (x : F.action.operators.H) (s : ℝ≥0),
        (laplace (YangMills.view F.action) x (s : ℝ) : ℂ) =
          inner ℂ (U x) (F.α.leaps.flow.E s (U x)) := by
  let qt := F.realization.qt
  have hCore := finalFieldCore F
  have hSelected := (YM.Next.BOUNDARY.both (s := F.room) F.phase qt.letters
    F.realization.allWorld F.realization.chosen).2
  obtain ⟨hSpin, U, a, _⟩ := hSelected.attachments F.action hCore
  obtain ⟨Y, hY, hReveal⟩ := hSelected.reveals
  obtain ⟨hr, hh⟩ := hReveal _ hCore.induced
  rw [← hSpin] at hr
  let P := YM.Next.BOUNDARY.selected_pantry (s := F.room) F.phase
  have hOnto := YM.EveryPhase.onto a hr P.adopted.laws.toSymmetric P.adopted.smooth
    P.present hh (hY.symm ▸ hSelected.corner)
  exact ⟨U, hOnto, a, laplace_eq_selected_heat_pairing a hCore⟩

/-- Each future word has a Wightman state with exactly its selected Euclidean
reflection Gram for every nonnegative time shift. -/
theorem final_selected_word_gram {g : YM.Gauge} {C : YM.Family g}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    (w : YM.OS.Future C.book YM.timeAxis) :
    ∃ x : F.action.operators.H, ∀ s : ℝ≥0,
      (laplace (YangMills.view F.action) x (s : ℝ) : ℂ) =
        (F.α.ensemble F.α.atPoint).gram YM.timeAxis w.val (YM.OS.travel w s).val := by
  obtain ⟨U, hOnto, _, hLaplace⟩ := final_selected_heat F
  obtain ⟨x, hx⟩ := hOnto (F.α.leaps.GNS.plant w)
  exact ⟨x, fun s => by rw [hLaplace, hx, selected_heat_pairing]⟩

/-- The reflected and shifted table Gram is read by the same quotient-field
correlation formula that the public hierarchy uses for the selected character. -/
theorem final_selected_gram_eq_correlation {g : YM.Gauge}
    {C : YM.Family g} {p : YM.Extraction.Order} {S : YM.Table C.book}
    (F : YM.Spec.Final C p S) (u v : YM.OS.Future C.book YM.timeAxis) (s : ℝ≥0) :
    let w := YM.Word.reflect u.val YM.timeAxis ++ (YM.OS.travel v s).val
    (F.α.ensemble F.α.atPoint).gram YM.timeAxis u.val (YM.OS.travel v s).val =
      S.useAt (F.α.ensemble F.α.atPoint) (YM.Word.positions w)
        (S.classTokens ∘ YM.Word.tokens w) := by
  let w := YM.Word.reflect u.val YM.timeAxis ++ (YM.OS.travel v s).val
  let P := YM.Next.BOUNDARY.selected_pantry (s := F.room) F.phase
  have hw : YM.Word.distinct w := YM.Word.twoSides u.property (YM.OS.travel v s).property
  exact (S.at_project _ P.adopted.laws.toSymmetric P.present hw _).symm

/-- The real diagonal of the selected table's shifted reflection Gram. -/
def selectedWordGram {g : YM.Gauge} {C : YM.Family g}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    (w : YM.OS.Future C.book YM.timeAxis) (s : ℝ≥0) : ℝ :=
  ((F.α.ensemble F.α.atPoint).gram YM.timeAxis w.val (YM.OS.travel w s).val).re

/-- In the same selected chamber, future words with all insertions strictly
after a fixed anchor still span densely. The Euclidean heat operator at that
anchor maps every plant into this family and has dense range. -/
theorem final_dense_selected_words_after {g : YM.Gauge}
    {C : YM.Family g} {p : YM.Extraction.Order} {S : YM.Table C.book}
    (F : YM.Spec.Final C p S) (anchor : ℝ≥0) :
    Dense (Submodule.span ℂ (F.α.leaps.GNS.plant ''
      {w : YM.OS.Future C.book YM.timeAxis |
        ∀ z ∈ w.val, (anchor : ℝ) < z.1 YM.timeAxis}) : Set F.α.leaps.H) := by
  let V := F.α.leaps
  have hImage :
      (V.flow.E anchor) '' (Submodule.span ℂ (range V.GNS.plant) : Set V.H) ⊆
        (Submodule.span ℂ (V.GNS.plant ''
          {w : YM.OS.Future C.book YM.timeAxis |
            ∀ z ∈ w.val, (anchor : ℝ) < z.1 YM.timeAxis}) : Set V.H) := by
    change (Submodule.map (V.flow.E anchor).toLinearMap _ : Set V.H) ⊆ _
    rw [Submodule.map_span]
    apply Submodule.span_mono
    rintro x ⟨_, ⟨w, rfl⟩, rfl⟩
    refine ⟨YM.OS.travel w anchor, ?_, V.atBirth anchor w⟩
    intro z hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    change (anchor : ℝ) < y.1 YM.timeAxis + _
    have hPos := w.property.2 y hy
    simpa using add_lt_add_right hPos (anchor : ℝ)
  exact ((V.flow.whole anchor).dense_image (V.flow.E anchor).continuous V.GNS.dense).mono
    hImage

/-- First differences need only be bounded on a generating family of selected plants.
The spectral projection vanishes on their complex span by linearity. -/
theorem final_massGap_of_dense_selected_word_firstDiff {g : YM.Gauge}
    {C : YM.Family g} {p : YM.Extraction.Order} {S : YM.Table C.book}
    (F : YM.Spec.Final C p S) {s : ℝ≥0} {M : ℝ} (hs : 0 < s) (hM : 0 < M)
    (words : Set (YM.OS.Future C.book YM.timeAxis))
    (hDense : Dense (Submodule.span ℂ (F.α.leaps.GNS.plant '' words) : Set F.α.leaps.H))
    (hDecay : ∀ w ∈ words, ∃ K : ℝ, ∀ᶠ k : ℕ in atTop,
      selectedWordGram F w (2 * k * s) - selectedWordGram F w ((2 * k + 1) * s) ≤
        K * Real.exp (-(2 * k * (s : ℝ) * M))) :
    MassGap (YangMills.view F.action) M := by
  obtain ⟨U, hOnto, a, hLaplace⟩ := final_selected_heat F
  let Q := F.α.leaps.flow.ℚmeasure.region (gapRegion M)
  let P := (YangMills.view F.action).energyMomentum.projection (gapRegion M)
  have hIntertwine (x : F.action.operators.H) : U (P x) = Q (U x) :=
    a.projections (finalFieldCore F) (gapRegion M) (measurableSet_gapRegion M) x
  have hPos := (YangMills.view_axioms F.action F.realization.qt).w0.positiveEnergy
  have hPlants (w : YM.OS.Future C.book YM.timeAxis) : w ∈ words → Q (F.α.leaps.GNS.plant w) = 0 := by
    intro hw
    obtain ⟨x, hx⟩ := hOnto (F.α.leaps.GNS.plant w)
    have hGram (t : ℝ≥0) :
        laplace (YangMills.view F.action) x (t : ℝ) = selectedWordGram F w t := by
      have h := hLaplace x t
      rw [hx, selected_heat_pairing] at h
      simpa [selectedWordGram] using congrArg Complex.re h
    obtain ⟨K, hK⟩ := hDecay w hw
    have hD : FirstDiffDecay (YangMills.view F.action) (s : ℝ) M x := by
      refine ⟨K, hK.mono fun k hk => ?_⟩
      have h0 := hGram (2 * (k : ℝ≥0) * s)
      have h1 := hGram ((2 * (k : ℝ≥0) + 1) * s)
      push_cast at h0 h1
      rwa [h0, h1]
    have hp : P x = 0 :=
      projection_zero_of_firstDiffDecay hPos (by exact_mod_cast hs) hM hD
    rw [← hx, ← hIntertwine, hp]
    change U (0 : F.action.operators.H) = 0
    exact map_zero U
  have hker : Submodule.span ℂ (F.α.leaps.GNS.plant '' words) ≤ LinearMap.ker Q.toLinearMap :=
    Submodule.span_le.2 (by rintro _ ⟨w, hw, rfl⟩; exact hPlants w hw)
  have hQ (y : F.α.leaps.H) : Q y = 0 := by
    have hy := closure_minimal hker Q.isClosed_ker (hDense y)
    exact hy
  have hInj : Function.Injective U :=
    (⟨U.toLinearMap, a.acts.scale⟩ : F.action.operators.H →ₗᵢ[ℂ] F.α.leaps.H).injective
  show P = 0
  ext x
  apply hInj
  rw [hIntertwine, hQ]
  change 0 = U (0 : F.action.operators.H)
  exact (map_zero U).symm

/-- First-difference bounds on the selected Euclidean generators imply the
mass gap of their public Wightman theory. The compactness of the lattice limit
and any estimate giving the common positive rate are separate inputs. -/
theorem final_massGap_of_selected_word_firstDiff {g : YM.Gauge}
    {C : YM.Family g} {p : YM.Extraction.Order} {S : YM.Table C.book}
    (F : YM.Spec.Final C p S) {s : ℝ≥0} {M : ℝ} (hs : 0 < s) (hM : 0 < M)
    (hDecay : ∀ w, ∃ K : ℝ, ∀ᶠ k : ℕ in atTop,
      selectedWordGram F w (2 * k * s) - selectedWordGram F w ((2 * k + 1) * s) ≤
        K * Real.exp (-(2 * k * (s : ℝ) * M))) :
    MassGap (YangMills.view F.action) M :=
  final_massGap_of_dense_selected_word_firstDiff F hs hM univ
    (by simpa only [image_univ] using F.α.leaps.GNS.dense)
    (fun w _ => hDecay w)

/-- The real reflected Gram on the unselected November table. -/
def unselectedWordGram {g : YM.Gauge} {C : YM.Family g} (S : YM.Table C.book)
    (w : YM.OS.Future C.book YM.timeAxis) (s : ℝ≥0) : ℝ :=
  (S.gram YM.timeAxis w.val (YM.OS.travel w s).val).re

/-- Read an unselected reflection Gram through the same separated quotient
correlation used for the matched Wilson point returns. -/
theorem final_unselected_gram_eq_correlation {g : YM.Gauge}
    {C : YM.Family g} {p : YM.Extraction.Order} {S : YM.Table C.book}
    (F : YM.Spec.Final C p S) (w : YM.OS.Future C.book YM.timeAxis) (s : ℝ≥0) :
    let q := YM.Word.reflect w.val YM.timeAxis ++ (YM.OS.travel w s).val
    unselectedWordGram S w s =
      (S.useAt S (YM.Word.positions q) (S.classTokens ∘ YM.Word.tokens q)).re := by
  have hq := YM.Word.twoSides w.property (YM.OS.travel w s).property
  exact congrArg Complex.re
    (S.at_project S F.room.kernel.laws.toSymmetric (fun _ => le_rfl) hq _).symm

/-- Late upper bounds on consecutive ratios of a nonnegative
log-convex sequence imply the same upper bound at every index. The
cross-multiplied form includes the identically zero sequence. -/
private theorem firstDiff_ratio_bound (D : ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (h0 : ∀ k, 0 ≤ D k)
    (hlog : ∀ k, D (k + 1) ^ 2 ≤ D k * D (k + 2))
    (hlate : ∃ᶠ k : ℕ in atTop, D (k + 1) ≤ q * D k) :
    ∀ k, D (k + 1) ≤ q * D k := by
  have propagate (k : ℕ) (hk : q * D k < D (k + 1)) :
      q * D (k + 1) < D (k + 2) := by
    have hp : 0 < D (k + 1) := (mul_nonneg hq (h0 k)).trans_lt hk
    by_contra! h
    have h₁ := mul_lt_mul_of_pos_right hk hp
    have h₂ := mul_le_mul_of_nonneg_left h (h0 k)
    nlinarith only [hlog k, h₁, h₂]
  intro k
  by_contra! hk
  have he : ∀ᶠ j : ℕ in atTop, q * D j < D (j + 1) := by
    filter_upwards [eventually_ge_atTop k] with j hj
    induction j, hj using Nat.le_induction with
    | base => exact hk
    | succ j _ ih => exact propagate j ih
  rcases (hlate.and_eventually he).exists with ⟨j, hj, hj'⟩
  exact (not_lt_of_ge hj) hj'

private lemma firstDiffKernel_succ (s : ℝ) (k : ℕ) (E : ℝ) :
    firstDiffKernel s (k + 1) E =
      firstDiffKernel s k E * Real.exp (-(2 * s * E)) := by
  unfold firstDiffKernel
  rw [Nat.cast_add, Nat.cast_one, mul_right_comm _ (1 - Real.exp (-(s * E))),
    ← Real.exp_add]
  congr 2
  ring

private theorem firstDiff_ratio_of_hole {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ν (Iio 0) = 0) {s M : ℝ} (hs : 0 ≤ s) (hM : 0 < M)
    (hHole : ν (Ioo 0 M) = 0) (k : ℕ) :
    (∫ E, firstDiffKernel s (k + 1) E ∂ν) ≤
      Real.exp (-(2 * s * M)) * (∫ E, firstDiffKernel s k E ∂ν) := by
  have hae : ∀ᵐ E ∂ν, E = 0 ∨ M ≤ E := by
    refine ae_iff.2 (measure_mono_null (fun E hE => ?_) (measure_union_null hν hHole))
    simp only [mem_setOf_eq, not_or, not_le] at hE
    rcases lt_trichotomy E 0 with h | h | h
    · exact Or.inl h
    · exact absurd h hE.1
    · exact Or.inr ⟨h, hE.2⟩
  rw [← integral_const_mul]
  refine integral_mono_ae (integrable_firstDiffKernel hν hs (k + 1))
    ((integrable_firstDiffKernel hν hs k).const_mul _) ?_
  filter_upwards [hae] with E hE
  rcases hE with rfl | hE
  · simp [firstDiffKernel]
  · rw [firstDiffKernel_succ, mul_comm (firstDiffKernel s k E)]
    apply mul_le_mul_of_nonneg_right _ (firstDiffKernel_nonneg hs k (hM.le.trans hE))
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hE (show 0 ≤ 2 * s by positivity)
    linarith

private lemma integral_firstDiff_quadratic {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ν (Iio 0) = 0) {s : ℝ} (hs : 0 ≤ s) (k : ℕ) (x : ℝ) :
    0 ≤ (∫ E, firstDiffKernel s (k + 2) E ∂ν) * (x * x) +
      (-2 * (∫ E, firstDiffKernel s (k + 1) E ∂ν)) * x +
      (∫ E, firstDiffKernel s k E ∂ν) := by
  have heq (E : ℝ) :
      firstDiffKernel s (k + 2) E * (x * x) + (-2 * firstDiffKernel s (k + 1) E) * x +
        firstDiffKernel s k E =
      firstDiffKernel s k E * (1 - x * Real.exp (-(2 * s * E))) ^ 2 := by
    rw [show k + 2 = (k + 1) + 1 by omega,
      firstDiffKernel_succ s (k + 1), firstDiffKernel_succ s k]
    ring
  have h : 0 ≤ ∫ E, firstDiffKernel s (k + 2) E * (x * x) +
      (-2 * firstDiffKernel s (k + 1) E) * x + firstDiffKernel s k E ∂ν := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_nonneg_of_Iio hν] with E hE
    rw [heq]
    exact mul_nonneg (firstDiffKernel_nonneg hs k hE) (sq_nonneg _)
  have h₂ := (integrable_firstDiffKernel hν hs (k + 2)).mul_const (x * x)
  have h₁ := ((integrable_firstDiffKernel hν hs (k + 1)).const_mul (-2)).mul_const x
  have hadd := integral_add (h₂.add h₁) (integrable_firstDiffKernel hν hs k)
  simp only [Pi.add_apply] at hadd
  rw [hadd, integral_add h₂ h₁, integral_mul_const, integral_mul_const, integral_const_mul] at h
  exact h

/-- The same positive Laplace mixture that appears in the November phase
transfer gives log-convex first differences, even before phase selection. -/
private theorem firstDiff_mixture_decay_of_ratio
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (ν : X → Measure ℝ)
    [∀ i, IsFiniteMeasure (ν i)] (hν : ∀ i, ν i (Iio 0) = 0)
    {s M : ℝ} (hs : 0 ≤ s)
    (hint : ∀ k, Integrable (fun i => ∫ E, firstDiffKernel s k E ∂ν i) μ)
    (hlate : ∃ᶠ k : ℕ in atTop,
      (∫ i, ∫ E, firstDiffKernel s (k + 1) E ∂ν i ∂μ) ≤
        Real.exp (-(2 * s * M)) * (∫ i, ∫ E, firstDiffKernel s k E ∂ν i ∂μ)) :
    ∃ K : ℝ, ∃ᶠ k : ℕ in atTop,
      (∫ i, ∫ E, firstDiffKernel s k E ∂ν i ∂μ) ≤
        K * Real.exp (-(2 * k * s * M)) := by
  let d (k : ℕ) (i : X) := ∫ E, firstDiffKernel s k E ∂ν i
  let D (k : ℕ) := ∫ i, d k i ∂μ
  let q := Real.exp (-(2 * s * M))
  have h0 (k : ℕ) : 0 ≤ D k := by
    exact integral_nonneg fun i => integral_nonneg_of_ae
      ((ae_nonneg_of_Iio (hν i)).mono fun E hE => firstDiffKernel_nonneg hs k hE)
  have hlog (k : ℕ) : D (k + 1) ^ 2 ≤ D k * D (k + 2) := by
    have hqform (x : ℝ) :
        0 ≤ D (k + 2) * (x * x) + (-2 * D (k + 1)) * x + D k := by
      have h : 0 ≤ ∫ i, d (k + 2) i * (x * x) + (-2 * d (k + 1) i) * x + d k i ∂μ :=
        integral_nonneg fun i => integral_firstDiff_quadratic (hν i) hs k x
      have h₂ : Integrable (fun i => d (k + 2) i * (x * x)) μ := (hint _).mul_const _
      have h₁ : Integrable (fun i => (-2 * d (k + 1) i) * x) μ :=
        ((hint _).const_mul (-2)).mul_const _
      have hadd := integral_add (h₂.add h₁) (hint k)
      simp only [Pi.add_apply] at hadd
      rw [hadd, integral_add h₂ h₁, integral_mul_const, integral_mul_const, integral_const_mul] at h
      exact h
    have hdisc := discrim_le_zero hqform
    unfold discrim at hdisc
    nlinarith only [hdisc]
  have hratio := firstDiff_ratio_bound D q (Real.exp_pos _).le h0 hlog hlate
  have hpow (k : ℕ) : D k ≤ D 0 * q ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc]
      exact (hratio k).trans (by
        rw [mul_comm q (D k)]
        exact mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le)
  refine ⟨D 0, (Eventually.of_forall fun k => ?_).frequently⟩
  change D k ≤ D 0 * Real.exp (-(2 * (k : ℝ) * s * M))
  have he (k : ℕ) : q ^ k = Real.exp (-(2 * (k : ℝ) * s * M)) := by
    dsimp [q]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [← he]
  exact hpow k

private theorem selected_word_firstDiff_of_unselected_test {g : YM.Gauge}
    {C : YM.Family g} {p : YM.Extraction.Order} {S : YM.Table C.book}
    (F : YM.Spec.Final C p S) {s : ℝ≥0} {M : ℝ} (hs : 0 < s) (hM : 0 < M)
    (w : YM.OS.Future C.book YM.timeAxis)
    (hTest :
      let A (k : ℕ) := unselectedWordGram S w (2 * k * s) -
        unselectedWordGram S w ((2 * k + 1) * s)
      (∃ K : ℝ, ∃ᶠ k : ℕ in atTop, A k ≤ K * Real.exp (-(2 * k * (s : ℝ) * M))) ∨
        (∃ᶠ k : ℕ in atTop, A (k + 1) ≤ Real.exp (-(2 * (s : ℝ) * M)) * A k)) :
    (∃ K : ℝ, ∀ᶠ k : ℕ in atTop,
      selectedWordGram F w (2 * k * s) - selectedWordGram F w ((2 * k + 1) * s) ≤
        K * Real.exp (-(2 * k * (s : ℝ) * M))) ∧
      (∀ k : ℕ,
        unselectedWordGram S w (2 * (k + 1) * s) -
            unselectedWordGram S w ((2 * (k + 1) + 1) * s) ≤
          Real.exp (-(2 * (s : ℝ) * M)) *
            (unselectedWordGram S w (2 * k * s) - unselectedWordGram S w ((2 * k + 1) * s))) := by
  obtain ⟨L, hL⟩ := YM.EveryPhase.all_characters F
  letI := F.phase.phase.decomposition.normalized
  letI := F.phase.phase.decomposition.support
  let G (t : ℝ≥0) (i : F.α.space.X) := unselectedWordGram (F.α.ensemble i) w t
  have hExpect (t : ℝ≥0) :
      Continuous (fun i => (F.α.ensemble i).gram YM.timeAxis w.val (YM.OS.travel w t).val) := by
    let q := YM.Word.reflect w.val YM.timeAxis ++ (YM.OS.travel w t).val
    have hq := YM.Word.twoSides w.property (YM.OS.travel w t).property
    obtain ⟨z, d, hz⟩ := YM.OS.Spread.Resolution.place_exists hq
    change Continuous fun i => (F.α.ensemble i).expect q
    simp_rw [fun i => F.phase.phase.chosen i q hq z d hz]
    exact F.phase.phase.decomposition.weak _
  have hCont (t : ℝ≥0) : Continuous (G t) := Complex.continuous_re.comp (hExpect t)
  have hMix (t : ℝ≥0) : (∫ i, G t i ∂F.α.space.μ) = unselectedWordGram S w t := by
    let q := YM.Word.reflect w.val YM.timeAxis ++ (YM.OS.travel w t).val
    have hq := YM.Word.twoSides w.property (YM.OS.travel w t).property
    have hInt : Integrable (fun i => (F.α.ensemble i).expect q) F.α.space.μ :=
      (hExpect t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change (∫ i, RCLike.re ((F.α.ensemble i).expect q) ∂F.α.space.μ) = RCLike.re (S.expect q)
    rw [integral_re hInt, hL.at_words q hq]
  choose x hx using fun i => hL.into_onto i ((L.chambers i).GNS.plant w)
  let θ (i : F.α.space.X) := YangMills.view (L.actors i)
  let ν (i : F.α.space.X) := energyMeasure (θ i) (x i)
  have hPos (i : F.α.space.X) := (YangMills.view_axioms _ (hL.isTheory i)).w0.positiveEnergy
  have hLap (i : F.α.space.X) (t : ℝ≥0) : laplace (θ i) (x i) (t : ℝ) = G t i := by
    have h := laplace_eq_selected_heat_pairing (L.links i) (L.cores i) (x i) t
    rw [hx, selected_heat_pairing] at h
    simpa [G, unselectedWordGram, θ] using congrArg Complex.re h
  have hMass (i : F.α.space.X) : (ν i).real univ = G 0 i := by
    rw [← hLap]
    simp [laplace, ν]
  let D (k : ℕ) (i : F.α.space.X) := G (2 * k * s) i - G ((2 * k + 1) * s) i
  have hDiff (k : ℕ) (i : F.α.space.X) :
      (∫ E, firstDiffKernel (s : ℝ) k E ∂ν i) = D k i := by
    have ha := hLap i (2 * (k : ℝ≥0) * s)
    have hb := hLap i ((2 * (k : ℝ≥0) + 1) * s)
    push_cast at ha hb
    rw [← laplace_firstDiff (hPos i) (x i) (by exact_mod_cast hs), ha, hb]
  have hDCont (k : ℕ) : Continuous (D k) := (hCont _).sub (hCont _)
  have hGInt (t : ℝ≥0) : Integrable (G t) F.α.space.μ :=
    (hCont t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hDInt (k : ℕ) : Integrable (D k) F.α.space.μ := (hGInt _).sub (hGInt _)
  have hUnselected (k : ℕ) : (∫ i, ∫ E, firstDiffKernel (s : ℝ) k E ∂ν i ∂F.α.space.μ) =
      unselectedWordGram S w (2 * k * s) - unselectedWordGram S w ((2 * k + 1) * s) := by
    simp_rw [hDiff]
    change (∫ i, G _ i - G _ i ∂F.α.space.μ) = _
    rw [integral_sub (hGInt _) (hGInt _), hMix, hMix]
  letI (i : F.α.space.X) : IsFiniteMeasure (ν i) := inferInstanceAs
    (IsFiniteMeasure (energyMeasure (θ i) (x i)))
  have hDecay' : ∃ K : ℝ, ∃ᶠ k : ℕ in atTop,
      (∫ i, ∫ E, firstDiffKernel (s : ℝ) k E ∂ν i ∂F.α.space.μ) ≤
        K * Real.exp (-(2 * k * (s : ℝ) * M)) := by
    rcases hTest with hDecay | hRatio
    · simpa only [hUnselected] using hDecay
    · exact firstDiff_mixture_decay_of_ratio F.α.space.μ ν
        (fun i => energyMeasure_Iio (hPos i) (x i)) (by exact_mod_cast hs.le)
        (fun k => by simpa only [hDiff] using hDInt k)
        (by simpa only [hUnselected] using hRatio)
  have hBound := firstDiff_le_of_mixture F.α.space.μ ν
    (fun i => energyMeasure_Iio (hPos i) (x i)) (by exact_mod_cast hs) hM
    (show Continuous (fun i => (ν i).real univ) by simpa only [hMass] using hCont 0)
    (fun k => by simpa only [hDiff] using hDCont k)
    (fun k => by simpa only [hDiff] using hDInt k) hDecay'
  constructor
  · refine ⟨G 0 F.α.atPoint, Eventually.of_forall fun k => ?_⟩
    simpa only [hDiff, hMass, D, G, unselectedWordGram, selectedWordGram] using hBound F.α.atPoint k
  · intro k
    have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
    have hHole (i : F.α.space.X) : ν i (Ioo 0 M) = 0 :=
      hole_of_firstDiff_le (energyMeasure_Iio (hPos i) (x i)) hs' hM
        ⟨(ν i).real univ, Eventually.of_forall (hBound i)⟩
    have hNext := hUnselected (k + 1)
    rw [Nat.cast_add, Nat.cast_one] at hNext
    rw [← hNext, ← hUnselected k, ← integral_const_mul]
    refine integral_mono
      (by simpa only [hDiff] using hDInt (k + 1))
      ((show Integrable (fun i => ∫ E, firstDiffKernel (s : ℝ) k E ∂ν i) F.α.space.μ by
        simpa only [hDiff] using hDInt k).const_mul _)
      (fun i => firstDiff_ratio_of_hole (energyMeasure_Iio (hPos i) (x i)) hs'.le hM (hHole i) k)

/-- A common late exponential envelope on the actual unselected word's first
differences gives the exact one-step ratio at every index. The argument applies
to its positive all-character Laplace mixture, including continuous spectra. -/
theorem unselectedWordGram_firstDiff_ratio_of_decay {g : YM.Gauge}
    {C : YM.Family g} {p : YM.Extraction.Order} {S : YM.Table C.book}
    (F : YM.Spec.Final C p S) {s : ℝ≥0} {M : ℝ} (hs : 0 < s) (hM : 0 < M)
    (w : YM.OS.Future C.book YM.timeAxis)
    (hDecay : ∃ K : ℝ, ∃ᶠ k : ℕ in atTop,
      unselectedWordGram S w (2 * k * s) - unselectedWordGram S w ((2 * k + 1) * s) ≤
        K * Real.exp (-(2 * k * (s : ℝ) * M))) :
    ∀ k : ℕ,
      unselectedWordGram S w (2 * (k + 1) * s) -
          unselectedWordGram S w ((2 * (k + 1) + 1) * s) ≤
        Real.exp (-(2 * (s : ℝ) * M)) *
          (unselectedWordGram S w (2 * k * s) - unselectedWordGram S w ((2 * k + 1) * s)) :=
  (selected_word_firstDiff_of_unselected_test F hs hM w (Or.inl hDecay)).2

/-- The same phase mixture promotes common-rate diagonal tests restricted to a
generating family of the selected GNS Hilbert space. -/
theorem final_massGap_of_dense_unselected_word_firstDiff {g : YM.Gauge}
    {C : YM.Family g} {p : YM.Extraction.Order} {S : YM.Table C.book}
    (F : YM.Spec.Final C p S) {s : ℝ≥0} {M : ℝ} (hs : 0 < s) (hM : 0 < M)
    (words : Set (YM.OS.Future C.book YM.timeAxis))
    (hDense : Dense (Submodule.span ℂ (F.α.leaps.GNS.plant '' words) : Set F.α.leaps.H))
    (hDecay : ∀ w ∈ words, ∃ K : ℝ, ∃ᶠ k : ℕ in atTop,
      unselectedWordGram S w (2 * k * s) - unselectedWordGram S w ((2 * k + 1) * s) ≤
        K * Real.exp (-(2 * k * (s : ℝ) * M))) :
    MassGap (YangMills.view F.action) M :=
  final_massGap_of_dense_selected_word_firstDiff F hs hM words hDense
    (fun w hw => (selected_word_firstDiff_of_unselected_test F hs hM w (Or.inl (hDecay w hw))).1)

/-- A common decay rate on the unselected, separated reflected-word first
differences gives the gap of the actual selected November actor. Positivity
comes from the native all-character attachments. The mixture measure and full
support come from the same Final witness as the selected table. -/
theorem final_massGap_of_unselected_word_firstDiff {g : YM.Gauge}
    {C : YM.Family g} {p : YM.Extraction.Order} {S : YM.Table C.book}
    (F : YM.Spec.Final C p S) {s : ℝ≥0} {M : ℝ} (hs : 0 < s) (hM : 0 < M)
    (hDecay : ∀ w, ∃ K : ℝ, ∃ᶠ k : ℕ in atTop,
      unselectedWordGram S w (2 * k * s) - unselectedWordGram S w ((2 * k + 1) * s) ≤
        K * Real.exp (-(2 * k * (s : ℝ) * M))) :
    MassGap (YangMills.view F.action) M := by
  exact final_massGap_of_dense_unselected_word_firstDiff F hs hM univ
    (by simpa only [image_univ] using F.α.leaps.GNS.dense)
    (fun w _ => hDecay w)

/-- A common late ratio ceiling on the unselected reflected word differences
implies a gap on the selected November theory. Each word can use a different
unbounded set of indices. The comparison uses no fitted prefactor. -/
theorem final_massGap_of_unselected_word_firstDiff_ratio {g : YM.Gauge}
    {C : YM.Family g} {p : YM.Extraction.Order} {S : YM.Table C.book}
    (F : YM.Spec.Final C p S) {s : ℝ≥0} {M : ℝ} (hs : 0 < s) (hM : 0 < M)
    (hRatio : ∀ w,
      let A (k : ℕ) := unselectedWordGram S w (2 * k * s) -
        unselectedWordGram S w ((2 * k + 1) * s)
      ∃ᶠ k : ℕ in atTop, A (k + 1) ≤ Real.exp (-(2 * (s : ℝ) * M)) * A k) :
    MassGap (YangMills.view F.action) M := by
  exact final_massGap_of_selected_word_firstDiff F hs hM fun w =>
    (selected_word_firstDiff_of_unselected_test F hs hM w (Or.inr (hRatio w))).1

/-- The native compactly supported word polynomials satisfy a cubic
upper bound on physical-time Laplace differences, with one prefactor for the
given polynomial across all characters. -/
theorem allPhase_localWord_firstDiff_le_inv_cube {g : YM.Gauge}
    {C : YM.Family g} {p : YM.Extraction.Order} {S : YM.Table C.book}
    {F : YM.Spec.Final C p S} {L : YM.EveryPhase.Almanac F}
    (hL : YM.EveryPhase.Completed F L) (w : YM.EveryPhase.SumOfWords S)
    (hw : YM.EveryPhase.finite w) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i (t s : ℝ≥0), 2 ≤ t →
      let θ := YangMills.view (L.actors i)
      let x := YM.EveryPhase.stands (L.actors i).operators w
      laplace θ x (t : ℝ) - laplace θ x ((t + s : ℝ≥0) : ℝ) ≤
        K * (s : ℝ) * (t : ℝ)⁻¹ ^ 3 := by
  obtain ⟨B, hB, hHeat⟩ := hL.heat w hw
  refine ⟨8 * Real.exp (-1) * B, by positivity, fun i t s ht => ?_⟩
  dsimp only
  let θ := YangMills.view (L.actors i)
  let x := YM.EveryPhase.stands (L.actors i).operators w
  let ν := (L.actors i).momentum.diagonal x
  let r : ℝ≥0 := t / 2
  have hr : 1 ≤ r := by
    change 1 ≤ t / 2
    exact (le_div_iff₀ (by norm_num)).2 (by simpa using ht)
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (zero_lt_one.trans_le hr)
  have htwo : (t : ℝ) = 2 * (r : ℝ) := by simp [r, mul_div_cancel₀]
  have hν : ∀ᵐ z ∂ν, 0 ≤ z YM.timeAxis :=
    (YM.EveryPhase.cave (L.cores i) x).mono fun _ hz => ((YM.Mink.cone_self _).mp hz).1
  let Q (u : ℝ≥0) := ∫ z in YM.EveryPhase.aboveE, YM.EveryPhase.boltz u z ∂ν
  have hQ (u : ℝ≥0) : laplace θ x (u : ℝ) = ν.real YM.EveryPhase.zeroE + Q u := by
    have h := laplace_eq_selected_heat_pairing (L.links i) (L.cores i) x u
    have hPair := YM.EveryPhase.bHeat_pair (L.links i) (L.cores i) u x
    unfold YM.EveryPhase.bHeat at hPair
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right] at hPair
    simp only [ContinuousLinearMap.comp_apply] at hPair
    rw [hPair, YM.EveryPhase.residual ν hν u] at h
    exact_mod_cast h
  have hQr : Q r ≤ B * (r : ℝ)⁻¹ ^ 2 := by
    have h := (hHeat i r hr).2
    change inner ℂ x
      ((YM.EveryPhase.bHeat (L.J i) r - (L.actors i).momentum.region YM.EveryPhase.zeroE) x)
        ≤ (↑(B * (r : ℝ)⁻¹ ^ 2) : ℂ) at h
    rw [YM.EveryPhase.residual_pair (L.links i) (L.cores i)] at h
    exact Complex.real_le_real.mp h
  have hPoint (z : YM.E4) :
      YM.EveryPhase.boltz t z - YM.EveryPhase.boltz (t + s) z ≤
        ((s : ℝ) * ((r : ℝ)⁻¹ * Real.exp (-1))) * YM.EveryPhase.boltz r z := by
    let E := z YM.timeAxis
    change Real.exp (-(t : ℝ) * E) - Real.exp (-((t + s : ℝ≥0) : ℝ) * E) ≤ _
    push_cast
    rw [show -((t : ℝ) + (s : ℝ)) * E = -(t : ℝ) * E + -(s : ℝ) * E by ring,
      Real.exp_add, ← mul_one_sub, htwo]
    have hInc : 1 - Real.exp (-(s : ℝ) * E) ≤ (s : ℝ) * E := by
      linarith [Real.add_one_le_exp (-(s : ℝ) * E)]
    have hMax : E * Real.exp (-(r : ℝ) * E) ≤ (r : ℝ)⁻¹ * Real.exp (-1) := by
      rw [← div_eq_inv_mul]
      apply (le_div_iff₀ hrpos).2
      simpa only [neg_mul, mul_comm (r : ℝ), mul_assoc] using
        Real.mul_exp_neg_le_exp_neg_one ((r : ℝ) * E)
    have hSplit : Real.exp (-(2 * (r : ℝ)) * E) =
        Real.exp (-(r : ℝ) * E) * Real.exp (-(r : ℝ) * E) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ ≤ Real.exp (-(2 * (r : ℝ)) * E) * ((s : ℝ) * E) :=
        mul_le_mul_of_nonneg_left hInc (Real.exp_pos _).le
      _ = (s : ℝ) * (E * Real.exp (-(r : ℝ) * E)) * YM.EveryPhase.boltz r z := by
        rw [hSplit, YM.EveryPhase.boltz]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hMax s.property) (Real.exp_pos _).le
  have hInt (u : ℝ≥0) :
      Integrable (YM.EveryPhase.boltz u) (ν.restrict YM.EveryPhase.aboveE) :=
    (YM.EveryPhase.boltz_int ν hν u).integrableOn
  have hScale : 0 ≤ (s : ℝ) * ((r : ℝ)⁻¹ * Real.exp (-1)) := by positivity
  calc
    laplace θ x (t : ℝ) - laplace θ x ((t + s : ℝ≥0) : ℝ) = Q t - Q (t + s) := by
      rw [hQ, hQ, add_sub_add_left_eq_sub]
    _ ≤ ((s : ℝ) * ((r : ℝ)⁻¹ * Real.exp (-1))) * Q r := by
      unfold Q
      rw [← integral_sub (hInt t) (hInt (t + s)), ← integral_const_mul]
      exact integral_mono_ae ((hInt t).sub (hInt (t + s))) ((hInt r).const_mul _)
        (ae_of_all _ hPoint)
    _ ≤ ((s : ℝ) * ((r : ℝ)⁻¹ * Real.exp (-1))) * (B * (r : ℝ)⁻¹ ^ 2) :=
      mul_le_mul_of_nonneg_left hQr hScale
    _ = 8 * Real.exp (-1) * B * (s : ℝ) * (t : ℝ)⁻¹ ^ 3 := by
      rw [htwo, mul_inv]
      ring

end NovemberBridge

#print axioms NovemberBridge.firstDiff_ratio_of_hole
#print axioms NovemberBridge.selected_word_firstDiff_of_unselected_test
#print axioms NovemberBridge.unselectedWordGram_firstDiff_ratio_of_decay
#print axioms NovemberBridge.laplace_eq_selected_heat_pairing
#print axioms NovemberBridge.selected_heat_packet_pairing
#print axioms NovemberBridge.final_selected_heat
#print axioms NovemberBridge.final_selected_word_gram
#print axioms NovemberBridge.final_selected_gram_eq_correlation
#print axioms NovemberBridge.final_dense_selected_words_after
#print axioms NovemberBridge.final_massGap_of_dense_selected_word_firstDiff
#print axioms NovemberBridge.final_massGap_of_dense_unselected_word_firstDiff
#print axioms NovemberBridge.final_massGap_of_selected_word_firstDiff
#print axioms NovemberBridge.final_unselected_gram_eq_correlation
#print axioms NovemberBridge.final_massGap_of_unselected_word_firstDiff
#print axioms NovemberBridge.final_massGap_of_unselected_word_firstDiff_ratio
#print axioms NovemberBridge.allPhase_localWord_firstDiff_le_inv_cube
