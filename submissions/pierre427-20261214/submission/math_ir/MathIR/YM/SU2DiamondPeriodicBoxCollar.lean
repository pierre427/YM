import MathIR.YM.SU2DiamondPeriodicLocalCorrelationLimit
import MathIR.YM.SU2DiamondPeriodicPlaquetteIncidence

/-! # Complete plaquette collars for a shared diamond and periodic interior box -/

open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU24DTorusReflectionPositivityAndLargeField
open MathIR.YM.SU2DiamondTorusDiagonalReflectionPositivityBridge
open MathIR.YM.SU2DiamondNativeCover
open MathIR.YM.SU2DiamondPeriodicLocalCorrelationLimit
open MathIR.YM.SU2DiamondPeriodicPlaquetteIncidence

namespace MathIR.YM.SU2DiamondPeriodicBoxCollar

variable {N R : ℕ} [NeZero N]

private def widen (x : Fin 4 → Fin R) : Fin 4 → Fin (R + 1) :=
  fun i => (x i).castSucc

private def back (x : Fin 4 → Fin R) (j : Fin 4) : Fin 4 → Fin R :=
  Function.update x j ⟨(x j).val - 1, (Nat.sub_le _ _).trans_lt (x j).isLt⟩

private def forward (x : Fin 4 → Fin R) (j : Fin 4) : Fin 4 → Fin (R + 1) :=
  Function.update (widen x) j (x j).succ

omit [NeZero N] in
private theorem torusStep_injective (j : Fin 4) :
    Function.Injective (fun x : Torus4D N => torusStep x j) := by
  intro a b h
  funext i
  have hi := congrFun h i
  by_cases hji : i = j
  · subst i
    simpa [torusStep, torusShift] using hi
  · simpa [torusStep, torusShift, hji] using hi

omit [NeZero N] in
private theorem back_step (x : Fin 4 → Fin R) (j : Fin 4) (hx : 0 < (x j).val) :
    torusStep (boxSite N R (widen (back x j))) j = boxSite N R (widen x) := by
  funext i
  by_cases h : i = j
  · subst i
    simp only [torusStep, torusShift, Function.update_self, boxSite, widen, back, Fin.val_castSucc]
    calc
      _ = ((((x j).val - 1 + 1 : ℕ)) : ZMod (2 * N)) := by rw [Nat.cast_add, Nat.cast_one]
      _ = _ := congrArg (fun k : ℕ => (k : ZMod (2 * N))) (Nat.sub_add_cancel (by omega))
  · simp [torusStep, torusShift, boxSite, widen, back, h]

omit [NeZero N] in
private theorem forward_site (x : Fin 4 → Fin R) (j : Fin 4) :
    boxSite N R (forward x j) = torusStep (boxSite N R (widen x)) j := by
  funext i
  by_cases h : i = j
  · subst i
    simp [forward, boxSite, widen, torusStep, torusShift, Nat.cast_succ]
  · simp [forward, boxSite, torusStep, torusShift, h]

/-- The active links are anchored at strictly positive coordinates less than
`R`. The surrounding chart additionally permits anchors at `0` and `R`. -/
def interiorLink (N : ℕ) (x : Fin 4 → Fin R) (d : Fin 4) : TorusLink N :=
  boxLink N R (widen x, d)

omit [NeZero N] in
/-- Every native plaquette touching an interior link has its anchor in the
patch of plaquettes. In particular the two backward edge positions are
covered, so no term of the interior-link action is omitted. -/
theorem nativeIncidence_in_patch (x : Fin 4 → Fin R) (d : Fin 4)
    (hx : ∀ i, 0 < (x i).val) (q : NativeIncidence (interiorLink N x d)) :
    ∃ p, patchPlaq N R p = q.1.1 := by
  rcases q with ⟨⟨⟨a,o⟩,k⟩,hk⟩
  have ha := congrArg (fun e : TorusLink N => e.1) hk
  change _ = boxSite N R (widen x) at ha
  fin_cases k
  · change a = _ at ha
    exact ⟨(x,o), Prod.ext ha.symm rfl⟩
  · change torusStep a o.1.1 = _ at ha
    have hb := torusStep_injective o.1.1 ((back_step x o.1.1 (hx _)).trans ha.symm)
    exact ⟨(back x o.1.1,o), Prod.ext hb rfl⟩
  · change torusStep a o.1.2 = _ at ha
    have hb := torusStep_injective o.1.2 ((back_step x o.1.2 (hx _)).trans ha.symm)
    exact ⟨(back x o.1.2,o), Prod.ext hb rfl⟩
  · change a = _ at ha
    exact ⟨(x,o), Prod.ext ha.symm rfl⟩

/-- Every diamond plaquette touching the projected interior link lies in
the image of the very same common patch of plaquettes. -/
theorem diamondIncidence_in_patch (x : Fin 4 → Fin R) (d : Fin 4)
    (hx : ∀ i, 0 < (x i).val) (q : DiamondIncidence (coverLink (interiorLink N x d))) :
    ∃ p, coverPlaq (patchPlaq N R p) = q.1.1 := by
  obtain ⟨v, hv⟩ := (coverIncidence_bijective (interiorLink N x d)).2 q
  obtain ⟨p,hp⟩ := nativeIncidence_in_patch x d hx v
  exact ⟨p, (congrArg coverPlaq hp).trans
    (congrArg (fun t : DiamondIncidence (coverLink (interiorLink N x d)) => t.1.1) hv)⟩

omit [NeZero N] in
/-- All four links of a plaquette in the patch lie in the chart. -/
theorem patch_nativeEdge_in_chart (p : (Fin 4 → Fin R) × Orient4D) (k : Fin 4) :
    ∃ e, boxLink N R e = nativeEdge (patchPlaq N R p) k := by
  rcases p with ⟨x,o⟩
  fin_cases k
  · exact ⟨(widen x,o.1.1), rfl⟩
  · exact ⟨(forward x o.1.1,o.1.2), Prod.ext (forward_site x _) rfl⟩
  · exact ⟨(forward x o.1.2,o.1.1), Prod.ext (forward_site x _) rfl⟩
  · exact ⟨(widen x,o.1.2), rfl⟩

/-- The common plaquette chart itself is injective after projection: no
interior interaction is counted twice in the diamond action. -/
theorem patch_coverPlaq_injective (hR : R < N) :
    Function.Injective (coverPlaq ∘ patchPlaq N R) := by
  intro p q h
  have hsite : (coverSite ∘ boxSite N R) (widen p.1) =
      (coverSite ∘ boxSite N R) (widen q.1) :=
    congrArg (fun p : DiamondPlaq N N (2*N) (2*N) => p.1) h
  have hw := boxSite_cover_injective hR hsite
  refine Prod.ext ?_ (congrArg (fun p : DiamondPlaq N N (2*N) (2*N) => p.2) h)
  funext i
  exact Fin.ext (congrArg (fun j : Fin (R + 1) => j.val) (congrFun hw i))

private abbrev BoxChart (R : ℕ) := (Fin 4 → Fin (R + 1)) × Fin 4

private abbrev PatchPlaq (R : ℕ) := (Fin 4 → Fin R) × Orient4D

omit [NeZero N] in
private theorem nativeHolonomy_congr (U U' : TorusLink N → SU2) (p : TorusPlaq N)
    (h : ∀ k, U (nativeEdge p k) = U' (nativeEdge p k)) :
    torusPlaqHolonomy U p = torusPlaqHolonomy U' p := by
  change U (nativeEdge p 0) * U (nativeEdge p 1) * (U (nativeEdge p 2))⁻¹ *
    (U (nativeEdge p 3))⁻¹ = U' (nativeEdge p 0) * U' (nativeEdge p 1) *
    (U' (nativeEdge p 2))⁻¹ * (U' (nativeEdge p 3))⁻¹
  rw [h 0, h 1, h 2, h 3]

private theorem diamondHolonomy_congr (U U' : DiamondConfig N N (2*N) (2*N))
    (p : DiamondPlaq N N (2*N) (2*N))
    (h : ∀ k, U (diamondEdge p k) = U' (diamondEdge p k)) :
    diamondPlaqHolonomy U p = diamondPlaqHolonomy U' p := by
  change U (diamondEdge p 0) * U (diamondEdge p 1) * (U (diamondEdge p 2))⁻¹ *
    (U (diamondEdge p 3))⁻¹ = U' (diamondEdge p 0) * U' (diamondEdge p 1) *
    (U' (diamondEdge p 2))⁻¹ * (U' (diamondEdge p 3))⁻¹
  rw [h 0, h 1, h 2, h 3]

private theorem patchHolonomy_match (U : TorusLink N → SU2)
    (V : DiamondConfig N N (2*N) (2*N))
    (h : ∀ e : BoxChart R, U (boxLink N R e) = V (coverLink (boxLink N R e)))
    (p : PatchPlaq R) : torusPlaqHolonomy U (patchPlaq N R p) =
      diamondPlaqHolonomy V (coverPlaq (patchPlaq N R p)) := by
  rw [← torusPlaqHolonomy_liftField]
  apply nativeHolonomy_congr
  intro k
  obtain ⟨e,he⟩ := patch_nativeEdge_in_chart (N := N) p k
  simpa only [he, liftField] using h e

private theorem sum_eq_patch {P : Type*} [Fintype P] (chart : PatchPlaq R → P)
    (hinj : Function.Injective chart) (F : P → ℝ)
    (h : ∀ p, F p ≠ 0 → ∃ q, chart q = p) : ∑ p, F p = ∑ q, F (chart q) := by
  classical
  rw [← Finset.sum_image (fun _ _ _ _ heq => hinj heq)]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) (fun p _ hp => ?_)
  by_contra hn
  obtain ⟨q, hq⟩ := h p hn
  exact hp (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, hq⟩)

/-- On either torus, any active replacement changes the trace sum only on
the literal interaction patch. The two pairs of fields may have unrelated collars. -/
theorem boxActionDifference_eq_patch (hR : R < N)
    (U U' : TorusLink N → SU2) (V V' : DiamondConfig N N (2*N) (2*N))
    (hsU : ∀ e, U' e ≠ U e → ∃ (x : Fin 4 → Fin R) (d : Fin 4), (∀ i, 0 < (x i).val) ∧ interiorLink N x d = e)
    (hsV : ∀ e, V' e ≠ V e → ∃ (x : Fin 4 → Fin R) (d : Fin 4), (∀ i, 0 < (x i).val) ∧ coverLink (interiorLink N x d) = e) :
    (∑ p : TorusPlaq N, (SU2.halfTr (torusPlaqHolonomy U' p) -
      SU2.halfTr (torusPlaqHolonomy U p))) =
      (∑ p : PatchPlaq R, (SU2.halfTr (torusPlaqHolonomy U' (patchPlaq N R p)) -
        SU2.halfTr (torusPlaqHolonomy U (patchPlaq N R p)))) ∧
    (∑ p : DiamondPlaq N N (2*N) (2*N), (SU2.halfTr (diamondPlaqHolonomy V' p) -
      SU2.halfTr (diamondPlaqHolonomy V p))) =
      ∑ p : PatchPlaq R, (SU2.halfTr (diamondPlaqHolonomy V' (coverPlaq (patchPlaq N R p))) -
        SU2.halfTr (diamondPlaqHolonomy V (coverPlaq (patchPlaq N R p)))) := by
  classical
  let f := fun p : TorusPlaq N => SU2.halfTr (torusPlaqHolonomy U' p) -
    SU2.halfTr (torusPlaqHolonomy U p)
  let g := fun p : DiamondPlaq N N (2*N) (2*N) => SU2.halfTr (diamondPlaqHolonomy V' p) -
    SU2.halfTr (diamondPlaqHolonomy V p)
  have hf (p : TorusPlaq N) (hp : f p ≠ 0) : ∃ q, patchPlaq N R q = p := by
    by_contra hn
    apply hp
    have hh : torusPlaqHolonomy U' p = torusPlaqHolonomy U p := by
      apply nativeHolonomy_congr
      intro k
      by_contra hk
      obtain ⟨x,d,hx,he⟩ := hsU (nativeEdge p k) hk
      exact hn (nativeIncidence_in_patch x d hx ⟨(p,k), he.symm⟩)
    simp [f, hh]
  have hg (p : DiamondPlaq N N (2*N) (2*N)) (hp : g p ≠ 0) :
      ∃ q, coverPlaq (patchPlaq N R q) = p := by
    by_contra hn
    apply hp
    have hh : diamondPlaqHolonomy V' p = diamondPlaqHolonomy V p := by
      apply diamondHolonomy_congr
      intro k
      by_contra hk
      obtain ⟨x,d,hx,he⟩ := hsV (diamondEdge p k) hk
      exact hn (diamondIncidence_in_patch x d hx ⟨(p,k), he.symm⟩)
    simp [g, hh]
  have hinj := patch_coverPlaq_injective hR
  exact ⟨sum_eq_patch _ (fun _ _ h => hinj (congrArg coverPlaq h)) f hf,
    sum_eq_patch (coverPlaq ∘ patchPlaq N R) hinj g hg⟩

/-- The full plaquette-action change of any perturbation supported inside the
box is identical on the two tori when both endpoint fields match on the common
chart. The complete interaction collar is included. -/
theorem boxActionDifference_match (hR : R < N)
    (U U' : TorusLink N → SU2) (V V' : DiamondConfig N N (2*N) (2*N))
    (hUV : ∀ e : BoxChart R, U (boxLink N R e) = V (coverLink (boxLink N R e)))
    (hUV' : ∀ e : BoxChart R, U' (boxLink N R e) = V' (coverLink (boxLink N R e)))
    (hsU : ∀ e, U' e ≠ U e → ∃ (x : Fin 4 → Fin R) (d : Fin 4), (∀ i, 0 < (x i).val) ∧ interiorLink N x d = e)
    (hsV : ∀ e, V' e ≠ V e → ∃ (x : Fin 4 → Fin R) (d : Fin 4), (∀ i, 0 < (x i).val) ∧ coverLink (interiorLink N x d) = e) :
    (∑ p : TorusPlaq N, (SU2.halfTr (torusPlaqHolonomy U' p) -
      SU2.halfTr (torusPlaqHolonomy U p))) =
    (∑ p : DiamondPlaq N N (2*N) (2*N), (SU2.halfTr (diamondPlaqHolonomy V' p) -
      SU2.halfTr (diamondPlaqHolonomy V p))) := by
  obtain ⟨hN, hD⟩ := boxActionDifference_eq_patch hR U U' V V' hsU hsV
  rw [hN, hD]
  apply Finset.sum_congr rfl
  intro p _
  simp only [patchHolonomy_match U V hUV p, patchHolonomy_match U' V' hUV' p]

/-- The full Boltzmann-weight ratio for a change inside the box matches at
every coupling. This cancels the exterior-only actions on the two tori. -/
theorem boxWilsonWeightRatio_match (hR : R < N) (β : ℝ)
    (U U' : TorusLink N → SU2) (V V' : DiamondConfig N N (2*N) (2*N))
    (hUV : ∀ e : BoxChart R, U (boxLink N R e) = V (coverLink (boxLink N R e)))
    (hUV' : ∀ e : BoxChart R, U' (boxLink N R e) = V' (coverLink (boxLink N R e)))
    (hsU : ∀ e, U' e ≠ U e → ∃ (x : Fin 4 → Fin R) (d : Fin 4), (∀ i, 0 < (x i).val) ∧ interiorLink N x d = e)
    (hsV : ∀ e, V' e ≠ V e → ∃ (x : Fin 4 → Fin R) (d : Fin 4), (∀ i, 0 < (x i).val) ∧ coverLink (interiorLink N x d) = e) :
    torusWilsonWeight N β U' / torusWilsonWeight N β U =
      diamondWilsonWeight β untwistedSign V' / diamondWilsonWeight β untwistedSign V := by
  have h := boxActionDifference_match hR U U' V V' hUV hUV' hsU hsV
  simp only [Finset.sum_sub_distrib] at h
  simp only [torusWilsonWeight, diamondWilsonWeight, ← Real.exp_sub, untwistedSign, one_mul,
    Finset.sum_sub_distrib]
  congr 1
  linear_combination β * h

#print axioms nativeIncidence_in_patch
#print axioms diamondIncidence_in_patch
#print axioms patch_nativeEdge_in_chart
#print axioms patch_coverPlaq_injective
#print axioms boxWilsonWeightRatio_match

end MathIR.YM.SU2DiamondPeriodicBoxCollar
