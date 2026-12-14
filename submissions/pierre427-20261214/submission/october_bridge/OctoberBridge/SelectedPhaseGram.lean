import OctoberBridge.WightmanGapCriterion
import PublicView
import YM.EveryPhase.Projection

/-!
# Laplace data and the selected October chamber

The pinned October attachment identifies the actual Wightman spectral data with
the heat Gram of its selected Osterwalder–Schrader chamber. Future word vectors
have the exact reflected and translated Gram from the selected table. This
identification supplies the continuum target for the lattice matching.
-/

set_option autoImplicit false

noncomputable section

namespace OctoberBridge

open Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace NNReal Topology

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
used by the October hierarchy. -/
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

/-- First-difference bounds on the selected Euclidean generators imply the
mass gap of their public Wightman theory. The compactness of the lattice limit
and any estimate giving the common positive rate are separate inputs. -/
theorem final_massGap_of_selected_word_firstDiff {g : YM.Gauge}
    {C : YM.Family g} {p : YM.Extraction.Order} {S : YM.Table C.book}
    (F : YM.Spec.Final C p S) {s : ℝ≥0} {M : ℝ} (hs : 0 < s) (hM : 0 < M)
    (hDecay : ∀ w, ∃ K : ℝ, ∀ᶠ k : ℕ in atTop,
      selectedWordGram F w (2 * k * s) - selectedWordGram F w ((2 * k + 1) * s) ≤
        K * Real.exp (-(2 * k * (s : ℝ) * M))) :
    MassGap (YangMills.view F.action) M := by
  obtain ⟨U, hOnto, a, hLaplace⟩ := final_selected_heat F
  let Q := F.α.leaps.flow.ℚmeasure.region (gapRegion M)
  let P := (YangMills.view F.action).energyMomentum.projection (gapRegion M)
  have hIntertwine (x : F.action.operators.H) : U (P x) = Q (U x) :=
    a.projections (finalFieldCore F) (gapRegion M) (measurableSet_gapRegion M) x
  have hPos := (YangMills.view_axioms F.action F.realization.qt).w0.positiveEnergy
  have hPlants (w : YM.OS.Future C.book YM.timeAxis) : Q (F.α.leaps.GNS.plant w) = 0 := by
    obtain ⟨x, hx⟩ := hOnto (F.α.leaps.GNS.plant w)
    have hGram (t : ℝ≥0) :
        laplace (YangMills.view F.action) x (t : ℝ) = selectedWordGram F w t := by
      have h := hLaplace x t
      rw [hx, selected_heat_pairing] at h
      simpa [selectedWordGram] using congrArg Complex.re h
    obtain ⟨K, hK⟩ := hDecay w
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
  have hker : Submodule.span ℂ (range F.α.leaps.GNS.plant) ≤ LinearMap.ker Q.toLinearMap :=
    Submodule.span_le.2 (by rintro _ ⟨w, rfl⟩; exact hPlants w)
  have hQ (y : F.α.leaps.H) : Q y = 0 := by
    have hy := closure_minimal hker Q.isClosed_ker (F.α.leaps.GNS.dense y)
    exact hy
  have hInj : Function.Injective U :=
    (⟨U.toLinearMap, a.acts.scale⟩ : F.action.operators.H →ₗᵢ[ℂ] F.α.leaps.H).injective
  show P = 0
  ext x
  apply hInj
  rw [hIntertwine, hQ]
  change 0 = U (0 : F.action.operators.H)
  exact (map_zero U).symm

end OctoberBridge

#print axioms OctoberBridge.laplace_eq_selected_heat_pairing
#print axioms OctoberBridge.selected_heat_packet_pairing
#print axioms OctoberBridge.final_selected_heat
#print axioms OctoberBridge.final_selected_word_gram
#print axioms OctoberBridge.final_selected_gram_eq_correlation
#print axioms OctoberBridge.final_massGap_of_selected_word_firstDiff
