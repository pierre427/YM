import MathIR.YM.SU2WilsonWindingPivotProduct
import MathIR.YM.SU2WilsonWindingOrbitChord

/-!
# Winding readout after the full diagonal pivot refresh

Each straight winding holonomy sees exactly one of the refreshed links.
Its half-trace becomes a translated one-link half-trace, and the winding
mean is their average on the actual spatial slice.
-/

set_option autoImplicit false

namespace MathIR.YM.SU2WilsonWindingPivotAffine

open MathIR.Bridge.CompactGroupOSInstantiation (SU2Mat)
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.BridgeOneSoftModes (linePt windingHol)
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2WilsonLocalPlaqJumpMoment (updateEdge)
open MathIR.YM.SU2WilsonWindingOrbitChord (meanWinding)
open MathIR.YM.SU2WilsonWindingPivotProduct
open scoped BigOperators

noncomputable section

variable {L : ℕ} [NeZero L]

local notation "Slice" => spatialTorus3D L
local notation "Cfg" => SpatialConfig Slice
local notation "Lines" => Fin L × Fin L

private theorem pivot_eq_lineEdge_iff (d : Fin 3) (x y : Lines) (k : Fin L) :
    ((linePt d k y.1 y.2, d) : (spatialTorus3D L).Edge) = windingDiagonalPivot d x ↔
      y = x ∧ k = y.1 + y.2 := by
  change windingLineEdge d y k = windingLineEdge d x (x.1 + x.2) ↔ _
  rw [windingLineEdge_eq_iff]
  constructor <;> rintro ⟨rfl, hk⟩ <;> exact ⟨rfl, hk⟩

private theorem updateEdge_apply_eq (X : Cfg) {e f : (spatialTorus3D L).Edge}
    (g : SU2Mat) (h : f = e) : updateEdge X e g f = g := by
  subst f
  simp [updateEdge]

private theorem updateEdge_apply_ne (X : Cfg) {e f : (spatialTorus3D L).Edge}
    (g : SU2Mat) (h : f ≠ e) : updateEdge X e g f = X f :=
  Function.update_of_ne h _ _

/-- Replace the diagonal pivot on each transverse line using the prescribed
array of link values. All other links are kept from the original slice. -/
def windingPivotFill (d : Fin 3) (g : Lines → SU2Mat) (U : Cfg) : Cfg :=
  (Finset.univ : Finset Lines).toList.foldl
    (fun X x => updateEdge X (windingDiagonalPivot d x) (g x)) U

private theorem windingPivotFill_apply_on (d : Fin 3) (g : Lines → SU2Mat) (U : Cfg)
    (xs : List Lines) (y : Lines) (k : Fin L) :
    (xs.foldl (fun X x => updateEdge X (windingDiagonalPivot d x) (g x)) U)
      ((linePt d k y.1 y.2, d) : (spatialTorus3D L).Edge) =
      if y ∈ xs ∧ k = y.1 + y.2 then g y else U (linePt d k y.1 y.2, d) := by
  induction xs generalizing U with
  | nil => simp
  | cons x xs ih =>
    classical
    rw [List.foldl_cons, ih]
    by_cases h : ((linePt d k y.1 y.2, d) : (spatialTorus3D L).Edge) = windingDiagonalPivot d x
    · obtain ⟨rfl, hk⟩ := (pivot_eq_lineEdge_iff d x y k).mp h
      rw [updateEdge_apply_eq U (g y) h]
      simp [hk]
    · rw [updateEdge_apply_ne U (g x) h]
      by_cases hk : k = y.1 + y.2
      · have hxy : y ≠ x := fun hxy => h ((pivot_eq_lineEdge_iff d x y k).mpr ⟨hxy, hk⟩)
        simp [hk, hxy]
      · simp [hk]

/-- The holonomy of one winding line after the full refresh is exactly the
holonomy obtained by changing only its own pivot. -/
theorem windingHol_windingPivotFill (d : Fin 3) (g : Lines → SU2Mat) (U : Cfg) (y : Lines) :
    windingHol d y.1 y.2 (windingPivotFill d g U) =
      windingHol d y.1 y.2 (updateEdge U (windingDiagonalPivot d y) (g y)) := by
  unfold windingHol
  apply congrArg List.prod
  apply List.map_congr_left
  intro k _
  rw [windingPivotFill, windingPivotFill_apply_on]
  by_cases h : k = y.1 + y.2
  · have he := (pivot_eq_lineEdge_iff d y y k).mpr ⟨rfl, h⟩
    rw [updateEdge_apply_eq U (g y) he]
    simp [h]
  · have he : ((linePt d k y.1 y.2, d) : (spatialTorus3D L).Edge) ≠ windingDiagonalPivot d y :=
      fun he => h ((pivot_eq_lineEdge_iff d y y k).mp he).2
    rw [updateEdge_apply_ne U (g y) he]
    simp [h]

private theorem list_prod_single_update {ι : Type*} [DecidableEq ι]
    (F : ι → SU2Mat) (k : ι) (xs : List ι) (hxs : xs.Nodup) (hk : k ∈ xs) :
    ∃ P Q : SU2Mat, ∀ g, (xs.map (fun j => if j = k then g else F j)).prod = P * g * Q := by
  induction xs with
  | nil => simp at hk
  | cons a xs ih =>
    have h := List.nodup_cons.mp hxs
    by_cases ha : a = k
    · subst a
      refine ⟨1, (xs.map F).prod, fun g => ?_⟩
      simp only [List.map_cons, List.prod_cons, one_mul]
      apply congrArg (g * ·)
      apply congrArg List.prod
      apply List.map_congr_left
      intro j hj
      exact if_neg (show j ≠ k from fun hjk => h.1 (hjk ▸ hj))
    · have hk' : k ∈ xs := (List.mem_cons.mp hk).resolve_left (Ne.symm ha)
      obtain ⟨P, Q, hp⟩ := ih h.2 hk'
      refine ⟨F a * P, Q, fun g => ?_⟩
      rw [List.map_cons, List.prod_cons, if_neg ha, hp]
      simp only [mul_assoc]

/-- Altering any longitudinal link on the winding line makes its
half-trace a translated one-link coordinate. -/
theorem halfReTr_windingHol_update_lineEdge (d : Fin 3) (U : Cfg) (y : Lines) (k : Fin L) :
    ∃ W : SU2Mat, ∀ g : SU2Mat,
      halfReTr (windingHol d y.1 y.2 (updateEdge U (windingLineEdge d y k) g)) =
        halfReTr (g * W) := by
  let F := fun j : Fin L => U (windingLineEdge d y j)
  obtain ⟨P, Q, hp⟩ := list_prod_single_update F k (List.finRange L)
    (List.nodup_finRange L) (List.mem_finRange k)
  refine ⟨Q * P, fun g => ?_⟩
  have hProd : windingHol d y.1 y.2 (updateEdge U (windingLineEdge d y k) g) =
      P * g * Q := by
    rw [← hp, windingHol_eq_product_lineEdges, windingLineEdges, List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro j _
    change updateEdge U (windingLineEdge d y k) g (windingLineEdge d y j) =
      if j = k then g else F j
    by_cases hj : j = k
    · subst j
      rw [updateEdge_apply_eq U g rfl, if_pos rfl]
    · have he : windingLineEdge d y j ≠ windingLineEdge d y k :=
        fun he => hj ((windingLineEdge_eq_iff d).mp he).2
      rw [updateEdge_apply_ne U g he, if_neg hj]
  rw [hProd]
  have hconj : P * (g * (Q * P)) * P⁻¹ = P * g * Q := by group
  rw [← hconj, halfReTr_conj]

theorem halfReTr_windingHol_update_mem_lineEdges (d : Fin 3) (U : Cfg) (y : Lines)
    {e : (spatialTorus3D L).Edge} (he : e ∈ windingLineEdges d y) :
    ∃ W : SU2Mat, ∀ g : SU2Mat, halfReTr (windingHol d y.1 y.2 (updateEdge U e g)) =
      halfReTr (g * W) := by
  obtain ⟨k, rfl⟩ := (mem_windingLineEdges_iff d y e).mp he
  exact halfReTr_windingHol_update_lineEdge d U y k

/-- Altering a link on one winding line leaves every distinct parallel
winding holonomy unchanged, before any averaging. -/
theorem windingHol_update_other_lineEdge (d : Fin 3) (U : Cfg) {y z : Lines}
    (hyz : y ≠ z) (k : Fin L) (g : SU2Mat) :
    windingHol d z.1 z.2 (updateEdge U (windingLineEdge d y k) g) = windingHol d z.1 z.2 U := by
  rw [windingHol_eq_product_lineEdges, windingHol_eq_product_lineEdges]
  apply congrArg List.prod
  apply List.map_congr_left
  intro e he
  obtain ⟨j, rfl⟩ := (mem_windingLineEdges_iff d z e).mp he
  exact updateEdge_apply_ne U g (windingLineEdge_ne_of_transverse_ne d (Ne.symm hyz) j k)

theorem windingHol_update_other_mem_lineEdges (d : Fin 3) (U : Cfg) {y z : Lines}
    (hyz : y ≠ z) {e : (spatialTorus3D L).Edge} (he : e ∈ windingLineEdges d y)
    (g : SU2Mat) :
    windingHol d z.1 z.2 (updateEdge U e g) = windingHol d z.1 z.2 U := by
  obtain ⟨k, rfl⟩ := (mem_windingLineEdges_iff d y e).mp he
  exact windingHol_update_other_lineEdge d U hyz k g

theorem updateEdge_comm_of_ne (U : Cfg) {e f : (spatialTorus3D L).Edge} (hef : e ≠ f)
    (g h : SU2Mat) :
    updateEdge (updateEdge U e g) f h = updateEdge (updateEdge U f h) e g := by
  unfold updateEdge
  exact Function.update_comm (β := fun _ => SU2Mat) hef g h U

theorem refreshMiddleLink_comm_of_ne (p : (Cfg × Cfg) × Cfg)
    {e f : (spatialTorus3D L).Edge} (hef : e ≠ f) (g h : SU2Mat) :
    refreshMiddleLink f (refreshMiddleLink e p g) h =
      refreshMiddleLink e (refreshMiddleLink f p h) g := by
  simp only [refreshMiddleLink, updateEdge_comm_of_ne p.1.2 hef g h]

/-- The diagonal-pivot formula is the corresponding arbitrary-position formula. -/
theorem halfReTr_windingHol_update_diagonalPivot (d : Fin 3) (U : Cfg) (y : Lines) :
    ∃ W : SU2Mat, ∀ g : SU2Mat,
      halfReTr (windingHol d y.1 y.2 (updateEdge U (windingDiagonalPivot d y) g)) =
        halfReTr (g * W) :=
  halfReTr_windingHol_update_lineEdge d U y (y.1 + y.2)

/-- Under the full pivot refresh the actual winding mean is the average of
the separate half-traces of the translated pivot draws. The translating
matrices depend on the original exterior but no other pivot draw. -/
theorem meanWinding_windingPivotFill_eq_sum (d : Fin 3) (U : Cfg) :
    ∃ W : Lines → SU2Mat, ∀ g : Lines → SU2Mat,
      (L : ℝ)^2 * meanWinding d (windingPivotFill d g U) =
        ∑ y, halfReTr (g y * W y) := by
  have h := fun y => halfReTr_windingHol_update_diagonalPivot d U y
  choose W hW using h
  refine ⟨W, fun g => ?_⟩
  have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  unfold meanWinding
  rw [mul_div_cancel₀ _ (sq_pos_of_pos hL).ne']
  apply Finset.sum_congr rfl
  intro y _
  rw [windingHol_windingPivotFill, hW]

/-- The winding readout of the refresh depends on the input slice only
through the unrefreshed coordinates. -/
theorem meanWinding_windingPivotFill_congr_exterior (d : Fin 3) (g : Lines → SU2Mat)
    (U V : Cfg) (hUV : ∀ e ∉ (windingDiagonalPivots d).toFinset, U e = V e) :
    meanWinding d (windingPivotFill d g U) = meanWinding d (windingPivotFill d g V) := by
  unfold meanWinding
  apply congrArg (fun x : ℝ => x / (L : ℝ)^2)
  apply Finset.sum_congr rfl
  intro y _
  apply congrArg halfReTr
  unfold windingHol
  apply congrArg List.prod
  apply List.map_congr_left
  intro k _
  simp only [windingPivotFill, windingPivotFill_apply_on]
  by_cases hk : k = y.1 + y.2
  · simp [hk]
  · simp only [hk, and_false, if_false]
    apply hUV
    intro he
    rw [List.mem_toFinset, windingDiagonalPivots, List.mem_map] at he
    obtain ⟨x, _, hx⟩ := he
    exact hk ((pivot_eq_lineEdge_iff d x y k).mp hx.symm).2

#print axioms meanWinding_windingPivotFill_congr_exterior
#print axioms halfReTr_windingHol_update_lineEdge
#print axioms windingHol_update_other_mem_lineEdges
#print axioms updateEdge_comm_of_ne
#print axioms refreshMiddleLink_comm_of_ne
#print axioms halfReTr_windingHol_update_diagonalPivot
#print axioms meanWinding_windingPivotFill_eq_sum

end

end MathIR.YM.SU2WilsonWindingPivotAffine
