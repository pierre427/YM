import MathIR.YM.SU2WilsonWindingOrbitChord
import MathIR.YM.SU2VolumeUniformLocalDoobEscapeBridge

/-!
# One-link affine formula for the winding mean
-/

set_option autoImplicit false

namespace MathIR.YM.SU2WilsonWindingPivot

open Finset
open MathIR.Bridge.CompactGroupOSInstantiation (SU2Mat)
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2HaarWeylPushforward (halfReTr)
open MathIR.YM.SU2VolumeUniformLocalDoobEscape (mergeOn)
open MathIR.YM.BridgeOneSoftModes (linePt windingHol)
open MathIR.YM.SU2WilsonWindingOrbitChord
open scoped BigOperators

noncomputable section

variable {L : ℕ} [NeZero L]
local notation "S" => spatialTorus3D L
local notation "Cfg" => SpatialConfig S

/-- The initial link on the reference line for the winding mean. -/
def windingPivot (d : Fin 3) : (spatialTorus3D L).Edge := (linePt d 0 0 0, d)

omit [NeZero L] in
private theorem linePt_injective (d : Fin 3) :
    Function.Injective (fun p : Fin L × Fin L × Fin L => linePt d p.1 p.2.1 p.2.2) := by
  intro ⟨k, u, v⟩ ⟨k', u', v'⟩ h
  fin_cases d <;> simp_all [linePt]

private theorem lineEdge_ne_pivot (d : Fin 3) (k u v : Fin L)
    (h : (k, u, v) ≠ (0, 0, 0)) :
    ((linePt d k u v, d) : (spatialTorus3D L).Edge) ≠ windingPivot d := by
  intro he
  exact h (linePt_injective d (congrArg Prod.fst he))

private theorem mergeOn_windingPivot_of_ne (d : Fin 3) (U V : Cfg)
    (e : (spatialTorus3D L).Edge) (he : e ≠ windingPivot d) :
    mergeOn S {windingPivot d} U V e = U e := by
  have hn : e ∉ ({windingPivot d} : Finset (spatialTorus3D L).Edge) :=
    fun h => he (Finset.mem_singleton.mp h)
  exact if_neg hn

/-- Refreshing the pivot replaces a single winding trace by an affine Haar half-trace. -/
theorem meanWinding_refresh_affine (d : Fin 3) (U : Cfg) :
    ∃ W : SU2Mat, ∃ b : ℝ, ∀ V : Cfg,
      (L : ℝ)^2 * meanWinding d (mergeOn S {windingPivot d} U V) =
        halfReTr (V (windingPivot d) * W) + b := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  let W := ((List.finRange l).map (fun k => U (linePt d k.succ 0 0, d))).prod
  let b : ℝ := ∑ x ∈ (Finset.univ.erase ((0, 0) : Fin (l + 1) × Fin (l + 1))),
    halfReTr (windingHol d x.1 x.2 U)
  refine ⟨W, b, fun V => ?_⟩
  have hPivot : windingHol d 0 0 (mergeOn (spatialTorus3D (l + 1)) {windingPivot d} U V) = V (windingPivot d) * W := by
    unfold windingHol
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    congr 1
    · simp [windingPivot, mergeOn]
    · apply congrArg List.prod
      apply List.map_congr_left
      intro k _
      have hne := lineEdge_ne_pivot d k.succ (0 : Fin (l + 1)) 0 (by simp)
      change mergeOn (spatialTorus3D (l + 1)) {windingPivot d} U V (linePt d k.succ 0 0, d) =
        U (linePt d k.succ 0 0, d)
      exact mergeOn_windingPivot_of_ne d U V (linePt d k.succ 0 0, d) hne
  have hOther (x : Fin (l + 1) × Fin (l + 1)) (hx : x ≠ (0, 0)) :
      windingHol d x.1 x.2 (mergeOn (spatialTorus3D (l + 1)) {windingPivot d} U V) = windingHol d x.1 x.2 U := by
    unfold windingHol
    apply congrArg List.prod
    apply List.map_congr_left
    intro k _
    have hne := lineEdge_ne_pivot d k x.1 x.2 (by
      intro h
      exact hx (congrArg Prod.snd h))
    exact mergeOn_windingPivot_of_ne d U V (linePt d k x.1 x.2, d) hne
  change ((l + 1 : ℕ) : ℝ)^2 * (_ / ((l + 1 : ℕ) : ℝ)^2) = _
  have hL : (0 : ℝ) < (l + 1 : ℕ) := by positivity
  rw [mul_div_cancel₀ _ (sq_pos_of_pos hL).ne']
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ ((0, 0) : Fin (l + 1) × Fin (l + 1))),
    hPivot, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  rw [hOther x (Finset.ne_of_mem_erase hx)]

#print axioms meanWinding_refresh_affine

end

end MathIR.YM.SU2WilsonWindingPivot
