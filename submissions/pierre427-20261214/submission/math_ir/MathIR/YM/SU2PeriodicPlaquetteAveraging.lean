import MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforwardBridge
import MathIR.YM.SU2WilsonPacketSlowModeExclusionBridge

/-!
# Translation averaging on the rectangular Wilson cylinder

Spatial plaquette defects of a fixed orientation have the same weighted
all-links integral at every spatial site and time. Their sum is controlled
by the full Wilson action defect on the same cylinder.
-/

set_option autoImplicit false

namespace MathIR.YM.SU2PeriodicPlaquetteAveraging

open MeasureTheory
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward
open MathIR.YM.SU2PeriodicTemporalWindingClusterTrace
open MathIR.YM.SU2WilsonPacketSlowModeExclusion (translateSite translateSlice measurePreserving_translateSlice)
open scoped BigOperators

noncomputable section

variable {L R : ℕ} [NeZero L] [NeZero R]

local notation "Site" => Fin L × Fin L × Fin L
local notation "Slice" => spatialTorus3D L
local notation "Cylinder" => (Fin R → SpatialConfig Slice) × PeriodicTemporalConfig Slice R
local notation "Haar" => full4DPeriodicHaar Slice R

private theorem measurePreserving_reindex {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (e : ι ≃ ι) :
    MeasurePreserving (fun (f : ι → α) i => f (e i)) (Measure.pi (fun _ : ι => μ))
      (Measure.pi (fun _ : ι => μ)) := by
  convert measurePreserving_piCongrLeft (fun _ : ι => μ) e.symm using 1
  funext f i
  change f (e i) = (Equiv.piCongrLeft (fun _ : ι => α) e.symm) f i
  simp [Equiv.piCongrLeft_apply]

private def shift (r : Fin R) (v : Site) (p : Cylinder) : Cylinder :=
  (fun t => translateSlice L v (p.1 (t + r)), fun t x => p.2 (t + r) (translateSite L v x))

private theorem measurePreserving_shift (r : Fin R) (v : Site) :
    MeasurePreserving (shift r v) Haar Haar := by
  have htS := measurePreserving_reindex (sliceHaar Slice) (Equiv.addRight r)
  have htT := measurePreserving_reindex (seamGaugeHaar Slice) (Equiv.addRight r)
  have hx := measurePreserving_reindex su2Haar (Equiv.addRight v)
  have hsT : MeasurePreserving (fun (g : GaugeGroup Slice) (x : Site) => g (translateSite L v x))
      (seamGaugeHaar Slice) (seamGaugeHaar Slice) := hx
  have hsS := measurePreserving_pi (fun _ : Fin R => sliceHaar Slice)
    (fun _ : Fin R => sliceHaar Slice) (fun _ => measurePreserving_translateSlice L v)
  have hsT' := measurePreserving_pi (fun _ : Fin R => seamGaugeHaar Slice)
    (fun _ : Fin R => seamGaugeHaar Slice) (fun _ => hsT)
  exact (hsS.comp htS).prod (hsT'.comp htT)

private theorem plaqHolonomy_shift (v : Site) (U : SpatialConfig Slice) (x : Site) (d : Fin 3) :
    plaqHolonomy Slice (translateSlice L v U) (x, d) =
      plaqHolonomy Slice U (translateSite L v x, d) := by
  obtain ⟨x, y, z⟩ := x
  unfold plaqHolonomy translateSlice translateSite spatialTorus3D
  fin_cases d <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, add_right_comm]

private theorem action_shift (r : Fin R) (v : Site) (p : Cylinder) :
    full4DPeriodicWilsonAction Slice R (shift r v p).1 (shift r v p).2 =
      full4DPeriodicWilsonAction Slice R p.1 p.2 := by
  let e : (spatialTorus3D L).Edge ≃ (spatialTorus3D L).Edge :=
    (Equiv.addRight v).prodCongr (Equiv.refl (Fin 3))
  unfold full4DPeriodicWilsonAction
  apply Fintype.sum_equiv (Equiv.addRight r)
  intro t
  change spatialWilsonAction Slice (translateSlice L v (p.1 (t + r))) + _ =
    spatialWilsonAction Slice (p.1 (t + r)) + _
  refine congrArg₂ (· + ·) ?_ ?_
  · unfold spatialWilsonAction
    exact Fintype.sum_equiv e _ _ fun ⟨x, d⟩ =>
      congrArg halfReTr (plaqHolonomy_shift v (p.1 (t + r)) x d)
  · apply Fintype.sum_equiv e
    intro a
    obtain ⟨⟨x, y, z⟩, d⟩ := a
    change halfReTr (temporalPlaqHolonomy Slice R (shift r v p).1 (shift r v p).2
      t ((x, y, z), d)) =
      halfReTr (temporalPlaqHolonomy Slice R p.1 p.2 (t + r) (translateSite L v (x, y, z), d))
    unfold temporalPlaqHolonomy shift translateSlice translateSite spatialTorus3D
    fin_cases d <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, add_right_comm]

private def weight (β : ℝ) (p : Cylinder) : ℝ :=
  Real.exp (β * full4DPeriodicWilsonAction Slice R p.1 p.2)

private theorem continuous_action :
    Continuous (fun p : Cylinder => full4DPeriodicWilsonAction Slice R p.1 p.2) := by
  unfold full4DPeriodicWilsonAction
  refine continuous_finsetSum _ fun t _ =>
    ((continuous_spatialWilsonAction Slice).comp ((continuous_apply t).comp continuous_fst)).add ?_
  refine continuous_finsetSum _ fun e _ => continuous_halfReTr.comp ?_
  unfold temporalPlaqHolonomy
  fun_prop

private theorem continuous_weight (β : ℝ) : Continuous (weight (L := L) (R := R) β) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_action)

private def defect (t : Fin R) (x : Site) (d : Fin 3) (p : Cylinder) : ℝ :=
  1 - halfReTr (plaqHolonomy Slice (p.1 t) (x, d))

omit [NeZero R] in
private theorem continuous_defect (t : Fin R) (x : Site) (d : Fin 3) :
    Continuous (defect t x d) :=
  continuous_const.sub <| continuous_halfReTr.comp <|
    (continuous_plaqHolonomy Slice (x, d)).comp ((continuous_apply t).comp continuous_fst)

omit [NeZero R] in
private theorem defect_nonneg (t : Fin R) (x : Site) (d : Fin 3) (p : Cylinder) :
    0 ≤ defect t x d p :=
  sub_nonneg.mpr (halfReTr_mem_Icc _).2

private theorem integral_defect_translate (β : ℝ)
    (t t' : Fin R) (x x' : Site) (d : Fin 3) :
    (∫ p, defect t x d p * weight β p ∂Haar) =
      ∫ p, defect t' x' d p * weight β p ∂Haar := by
  let f : Cylinder → ℝ := fun p => defect t x d p * weight β p
  have hf : Continuous f := (continuous_defect t x d).mul (continuous_weight β)
  let s := shift (t' - t) (x' - x)
  have hs : MeasurePreserving s Haar Haar := measurePreserving_shift _ _
  have hmap := integral_map (μ := Haar) (φ := s) (f := f)
    hs.measurable.aemeasurable hf.measurable.aestronglyMeasurable
  rw [hs.map_eq] at hmap
  rw [show (∫ p, defect t x d p * weight β p ∂Haar) = ∫ p, f p ∂Haar from rfl, hmap]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun p => ?_
  have ht : t + (t' - t) = t' := by abel
  have hx : translateSite L (x' - x) x = x' := by
    change x + (x' - x) = x'
    abel
  have hweight : weight β (s p) = weight β p := by rw [weight, weight, action_shift]
  change defect t x d (s p) * weight β (s p) = defect t' x' d p * weight β p
  rw [hweight]
  unfold defect
  change (1 - halfReTr (plaqHolonomy Slice (translateSlice L (x' - x)
      (p.1 (t + (t' - t)))) (x, d))) * weight β p = _
  rw [plaqHolonomy_shift, ht, hx]

/-- The two half-traces at the same spatial plaquette and two prescribed times
can be spatially translated together in the weighted all-links integral. -/
theorem integral_spatialPlaquetteHalfTracePair_translate (β : ℝ)
    (t : Fin R) (x x' : Site) (d : Fin 3) :
    (∫ p, halfReTr (plaqHolonomy Slice (p.1 0) (x, d)) *
      halfReTr (plaqHolonomy Slice (p.1 t) (x, d)) *
      Real.exp (β * full4DPeriodicWilsonAction Slice R p.1 p.2) ∂Haar) =
      ∫ p, halfReTr (plaqHolonomy Slice (p.1 0) (x', d)) *
        halfReTr (plaqHolonomy Slice (p.1 t) (x', d)) *
        Real.exp (β * full4DPeriodicWilsonAction Slice R p.1 p.2) ∂Haar := by
  let f : Cylinder → ℝ := fun p => halfReTr (plaqHolonomy Slice (p.1 0) (x, d)) *
    halfReTr (plaqHolonomy Slice (p.1 t) (x, d)) * weight β p
  have htrace (k : Fin R) :
      Continuous (fun p : Cylinder => halfReTr (plaqHolonomy Slice (p.1 k) (x, d))) :=
    continuous_halfReTr.comp ((continuous_plaqHolonomy Slice (x, d)).comp
      ((continuous_apply k).comp continuous_fst))
  have hf : Continuous f := ((htrace 0).mul (htrace t)).mul (continuous_weight β)
  let s := shift (0 : Fin R) (x' - x)
  have hs : MeasurePreserving s Haar Haar := measurePreserving_shift _ _
  have hmap := integral_map (μ := Haar) (φ := s) (f := f)
    hs.measurable.aemeasurable hf.measurable.aestronglyMeasurable
  rw [hs.map_eq] at hmap
  change (∫ p, f p ∂Haar) = _
  rw [hmap]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun p => ?_
  have hx : translateSite L (x' - x) x = x' := by
    change x + (x' - x) = x'
    abel
  have hweight : weight β (s p) = weight β p := by rw [weight, weight, action_shift]
  change halfReTr (plaqHolonomy Slice (translateSlice L (x' - x) (p.1 (0 + 0))) (x, d)) *
    halfReTr (plaqHolonomy Slice (translateSlice L (x' - x) (p.1 (t + 0))) (x, d)) *
      weight β (s p) = _
  simp only [plaqHolonomy_shift, add_zero, hx, hweight]
  rfl

#print axioms integral_spatialPlaquetteHalfTracePair_translate

/-- The weighted integral of one spatial plaquette defect times the
space-time volume equals the weighted sum over its fixed orientation. -/
theorem spatialPlaquetteDefect_mul_volume_eq_orientation (β : ℝ)
    (t : Fin R) (x : Site) (d : Fin 3) :
    ((R : ℝ) * (L : ℝ)^3) *
      (∫ p, (1 - halfReTr (plaqHolonomy Slice (p.1 t) (x, d))) *
        Real.exp (β * full4DPeriodicWilsonAction Slice R p.1 p.2) ∂Haar) =
      ∫ p, (∑ u : Fin R, ∑ y : Site, (1 - halfReTr (plaqHolonomy Slice (p.1 u) (y, d)))) *
        Real.exp (β * full4DPeriodicWilsonAction Slice R p.1 p.2) ∂Haar := by
  classical
  let f (u : Fin R) (y : Site) (p : Cylinder) := defect u y d p * weight β p
  have hc (u : Fin R) (y : Site) : Continuous (f u y) :=
    (continuous_defect u y d).mul (continuous_weight β)
  change _ * (∫ p, f t x p ∂Haar) =
    ∫ p, (∑ u : Fin R, ∑ y : Site, defect u y d p) * weight β p ∂Haar
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun u _ =>
    (continuous_finsetSum _ fun y _ => hc u y).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  simp_rw [integral_finsetSum _ (fun y _ => (hc _ y).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  have h (u : Fin R) (y : Site) : (∫ p, f u y p ∂Haar) = ∫ p, f t x p ∂Haar :=
    integral_defect_translate β u t y x d
  simp_rw [h]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_prod, nsmul_eq_mul,
    Nat.cast_mul]
  ring

#print axioms spatialPlaquetteDefect_mul_volume_eq_orientation

private theorem orientationDefect_le_total (d : Fin 3) (p : Cylinder) :
    (∑ t : Fin R, ∑ x : Site, defect t x d p) ≤
      6 * ((R : ℝ) * (L : ℝ)^3) - full4DPeriodicWilsonAction Slice R p.1 p.2 := by
  classical
  have hr (t : Fin R) : (∑ x : Site, defect t x d p) ≤
      ∑ q : (spatialTorus3D L).Plaq, (1 - halfReTr (plaqHolonomy Slice (p.1 t) q)) := by
    change _ ≤ ∑ q : Site × Fin 3, (1 - halfReTr (plaqHolonomy Slice (p.1 t) q))
    rw [Fintype.sum_prod_type (fun q : Site × Fin 3 =>
      1 - halfReTr (plaqHolonomy Slice (p.1 t) q))]
    apply Finset.sum_le_sum
    intro x _
    exact Finset.single_le_sum (f := fun j : Fin 3 => defect t x j p)
      (fun j _ => defect_nonneg t x j p) (Finset.mem_univ d)
  have htemporal (t : Fin R) : 0 ≤
      ∑ e : (spatialTorus3D L).Edge, (1 - halfReTr (temporalPlaqHolonomy Slice R p.1 p.2 t e)) :=
    Finset.sum_nonneg fun e _ => sub_nonneg.mpr (halfReTr_mem_Icc _).2
  calc
    _ ≤ ∑ t : Fin R,
        ((∑ q : (spatialTorus3D L).Plaq, (1 - halfReTr (plaqHolonomy Slice (p.1 t) q))) +
          ∑ e : (spatialTorus3D L).Edge, (1 - halfReTr (temporalPlaqHolonomy Slice R p.1 p.2 t e))) :=
      Finset.sum_le_sum fun t _ => (hr t).trans (le_add_of_nonneg_right (htemporal t))
    _ = _ := by
      have hP : Fintype.card (spatialTorus3D L).Plaq = L * (L * L) * 3 := by
        change Fintype.card (Site × Fin 3) = _
        simp only [Fintype.card_prod, Fintype.card_fin]
      have hE : Fintype.card (spatialTorus3D L).Edge = L * (L * L) * 3 := hP
      unfold full4DPeriodicWilsonAction spatialWilsonAction
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, hP, hE]
      trans ∑ t : Fin R, (6 * (L : ℝ)^3 -
        ((∑ q : (spatialTorus3D L).Plaq, halfReTr (plaqHolonomy Slice (p.1 t) q)) +
          ∑ e : (spatialTorus3D L).Edge, halfReTr (temporalPlaqHolonomy Slice R p.1 p.2 t e)))
      · apply Finset.sum_congr rfl
        intro t _
        push_cast
        ring
      · rw [Finset.sum_sub_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- The defect at one spatial plaquette, weighted by the actual Wilson
Boltzmann factor and multiplied by the space-time volume, is bounded by the
weighted full action defect, keeping both integrals on the original Haar law. -/
theorem spatialPlaquetteDefect_mul_volume_le_total (β : ℝ)
    (t : Fin R) (x : Site) (d : Fin 3) :
    ((R : ℝ) * (L : ℝ)^3) *
      (∫ p, (1 - halfReTr (plaqHolonomy Slice (p.1 t) (x, d))) *
        Real.exp (β * full4DPeriodicWilsonAction Slice R p.1 p.2) ∂Haar) ≤
      ∫ p, (6 * ((R : ℝ) * (L : ℝ)^3) - full4DPeriodicWilsonAction Slice R p.1 p.2) *
        Real.exp (β * full4DPeriodicWilsonAction Slice R p.1 p.2) ∂Haar := by
  rw [spatialPlaquetteDefect_mul_volume_eq_orientation β t x d]
  have hsum : Continuous (fun p : Cylinder => ∑ t : Fin R, ∑ x : Site, defect t x d p) :=
    continuous_finsetSum _ fun t _ => continuous_finsetSum _ fun x _ => continuous_defect t x d
  have htotal : Continuous (fun p : Cylinder =>
      6 * ((R : ℝ) * (L : ℝ)^3) - full4DPeriodicWilsonAction Slice R p.1 p.2) :=
    continuous_const.sub continuous_action
  exact integral_mono
    ((hsum.mul (continuous_weight β)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((htotal.mul (continuous_weight β)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun p => mul_le_mul_of_nonneg_right (orientationDefect_le_total d p) (Real.exp_pos _).le)

open MathIR.YM.OsterwalderSeiler (BoundedMeasurableObs)

/-- Averaging a bounded measurable mark over spatial anchors preserves its mixed
moment with an invariant mark on the actual finite-period all-links Wilson law.
The displayed numerator may be divided by the common partition function. -/
theorem periodic_spatial_average_mixed (β : ℝ) (t u : Fin R)
    (F G : BoundedMeasurableObs (SpatialConfig Slice))
    (hG : ∀ v U, G (translateSlice L v U) = G U) :
    (∫ p : Cylinder, ((∑ v : Site, F (translateSlice L v (p.1 t))) / Fintype.card Site) *
      G (p.1 u) * Real.exp (β * full4DPeriodicWilsonAction Slice R p.1 p.2) ∂Haar) =
      ∫ p : Cylinder, F (p.1 t) * G (p.1 u) *
        Real.exp (β * full4DPeriodicWilsonAction Slice R p.1 p.2) ∂Haar := by
  let f := fun p : Cylinder => F (p.1 t) * G (p.1 u) * weight β p
  let term := fun (v : Site) (p : Cylinder) =>
    F (translateSlice L v (p.1 t)) * G (p.1 u) * weight β p
  have hf : Measurable f := ((F.measurable'.comp ((measurable_pi_apply t).comp measurable_fst)).mul
    (G.measurable'.comp ((measurable_pi_apply u).comp measurable_fst))).mul (continuous_weight β).measurable
  have ht (v : Site) (p : Cylinder) : f (shift (0 : Fin R) v p) = term v p := by
    change F (translateSlice L v (p.1 (t+0))) * G (translateSlice L v (p.1 (u+0))) *
      Real.exp (β * full4DPeriodicWilsonAction Slice R _ _) = _
    rw [add_zero, add_zero, hG, action_shift]
    rfl
  have hs (v : Site) : (∫ p, term v p ∂Haar) = ∫ p, f p ∂Haar := by
    have hp := measurePreserving_shift (0 : Fin R) v
    have hm := integral_map (μ := Haar) hp.measurable.aemeasurable hf.aestronglyMeasurable
    rw [hp.map_eq] at hm
    simpa only [ht] using hm.symm
  obtain ⟨A,hA⟩ := F.bounded'
  obtain ⟨B,hB⟩ := G.bounded'
  have hi (v : Site) : Integrable (term v) Haar := by
    apply ((continuous_weight (L := L) (R := R) β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).bdd_mul (c := A*B)
    · exact ((F.measurable'.comp ((SU2WilsonPacketSlowModeExclusion.measurable_translateSlice L v).comp
        ((measurable_pi_apply t).comp measurable_fst))).mul
        (G.measurable'.comp ((measurable_pi_apply u).comp measurable_fst))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hA (translateSlice L v (p.1 t))) (hB (p.1 u)) (abs_nonneg _)
          ((abs_nonneg (F (p.1 t))).trans (hA (p.1 t)))
  have heq (p : Cylinder) : ((∑ v : Site, F (translateSlice L v (p.1 t))) / Fintype.card Site) *
      G (p.1 u) * weight β p = (∑ v, term v p) / Fintype.card Site := by
    simp only [term, ← Finset.sum_mul]
    ring
  change (∫ p : Cylinder, _ * _ * weight β p ∂Haar) = ∫ p, f p ∂Haar
  simp_rw [heq]
  rw [integral_div, integral_finsetSum _ (fun v _ => hi v)]
  simp_rw [hs]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

#print axioms periodic_spatial_average_mixed

#print axioms spatialPlaquetteDefect_mul_volume_le_total

/-- The three temporal plaquette defects based at the same spacetime corner. -/
def temporalCornerDefect (t : Fin R) (x : Site) (p : Cylinder) : ℝ :=
  ∑ d : Fin 3, (1 - halfReTr (temporalPlaqHolonomy Slice R p.1 p.2 t (x, d)))

private theorem continuous_temporalCornerDefect (t : Fin R) (x : Site) :
    Continuous (temporalCornerDefect t x) := by
  unfold temporalCornerDefect
  refine continuous_finsetSum _ fun d _ => continuous_const.sub (continuous_halfReTr.comp ?_)
  unfold temporalPlaqHolonomy
  fun_prop

private theorem temporalCornerDefect_shift (t r : Fin R) (x v : Site) (p : Cylinder) :
    temporalCornerDefect t x (shift r v p) = temporalCornerDefect (t+r) (translateSite L v x) p := by
  unfold temporalCornerDefect
  refine Finset.sum_congr rfl fun d _ => ?_
  obtain ⟨x,y,z⟩ := x
  unfold temporalPlaqHolonomy shift translateSlice translateSite spatialTorus3D
  fin_cases d <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, add_right_comm]

private theorem integral_temporalCornerDefect_translate (β : ℝ)
    (t t' : Fin R) (x x' : Site) :
    (∫ p, temporalCornerDefect t x p * weight β p ∂Haar) =
      ∫ p, temporalCornerDefect t' x' p * weight β p ∂Haar := by
  let f : Cylinder → ℝ := fun p => temporalCornerDefect t x p * weight β p
  have hf : Continuous f := (continuous_temporalCornerDefect t x).mul (continuous_weight β)
  let s := shift (t' - t) (x' - x)
  have hs : MeasurePreserving s Haar Haar := measurePreserving_shift _ _
  have hmap := integral_map (μ := Haar) (φ := s) (f := f)
    hs.measurable.aemeasurable hf.measurable.aestronglyMeasurable
  rw [hs.map_eq] at hmap
  change (∫ p, f p ∂Haar) = _
  rw [hmap]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun p => ?_
  have ht : t + (t' - t) = t' := by abel
  have hx : translateSite L (x' - x) x = x' := by
    change x + (x' - x) = x'
    abel
  change temporalCornerDefect t x (s p) * weight β (s p) = _
  rw [temporalCornerDefect_shift, ht, hx]
  simp only [weight, s, action_shift]

private theorem sum_temporalCornerDefect_le_total (p : Cylinder) :
    (∑ t : Fin R, ∑ x : Site, temporalCornerDefect t x p) ≤
      6 * ((R : ℝ) * (L : ℝ)^3) - full4DPeriodicWilsonAction Slice R p.1 p.2 := by
  have hCard : Fintype.card (Slice).Plaq = L * (L * L) * 3 := by
    change Fintype.card (Site × Fin 3) = _
    simp only [Fintype.card_prod, Fintype.card_fin]
  have hEdge : Fintype.card (Slice).Edge = L * (L * L) * 3 := hCard
  have hSp (t : Fin R) :
      spatialWilsonAction Slice (p.1 t) ≤ (L : ℝ) * (L * L) * 3 := by
    refine (le_abs_self _).trans ?_
    have h := abs_spatialWilsonAction_le Slice (p.1 t)
    rw [hCard] at h
    exact_mod_cast h
  have hPer (t : Fin R) :
      (∑ x : Site, temporalCornerDefect t x p) ≤
      6 * (L : ℝ)^3 - (spatialWilsonAction Slice (p.1 t) +
        ∑ e : (Slice).Edge, halfReTr (temporalPlaqHolonomy Slice R p.1 p.2 t e)) := by
    unfold temporalCornerDefect
    rw [← Fintype.sum_prod_type (fun e : Site × Fin 3 =>
      1 - halfReTr (temporalPlaqHolonomy Slice R p.1 p.2 t e))]
    change (∑ e : (Slice).Edge, (1 - halfReTr (temporalPlaqHolonomy Slice R p.1 p.2 t e))) ≤ _
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hEdge, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith only [hSp t]
  refine (Finset.sum_le_sum fun t _ => hPer t).trans ?_
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, full4DPeriodicWilsonAction]
  ring_nf
  exact le_rfl

/-- The weighted defects of the three temporal faces at one corner, multiplied
by the spacetime volume, are bounded by the weighted full action deficit. -/
theorem temporalCornerDefect_mul_volume_le_total (β : ℝ) (t : Fin R) (x : Site) :
    ((R : ℝ) * (L : ℝ)^3) * (∫ p, temporalCornerDefect t x p * weight β p ∂Haar) ≤
    ∫ p, (6 * ((R : ℝ) * (L : ℝ)^3) -
      full4DPeriodicWilsonAction Slice R p.1 p.2) * weight β p ∂Haar := by
  classical
  let f (u : Fin R) (y : Site) (p : Cylinder) := temporalCornerDefect u y p * weight β p
  have hc (u : Fin R) (y : Site) : Continuous (f u y) :=
    (continuous_temporalCornerDefect u y).mul (continuous_weight β)
  have hsum : Continuous (fun p : Cylinder => ∑ u : Fin R, ∑ y : Site, f u y p) :=
    continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun y _ => hc u y
  have htotal : Continuous (fun p : Cylinder => (6 * ((R : ℝ) * (L : ℝ)^3) -
      full4DPeriodicWilsonAction Slice R p.1 p.2) * weight β p) :=
    (continuous_const.sub continuous_action).mul (continuous_weight β)
  have hInt :
      ((R : ℝ) * (L : ℝ)^3) * (∫ p, f t x p ∂Haar) =
        ∫ p, (∑ u : Fin R, ∑ y : Site, f u y p) ∂Haar := by
    rw [integral_finsetSum _ (fun u _ => (continuous_finsetSum _ fun y _ => hc u y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp_rw [integral_finsetSum _ (fun y _ => (hc _ y).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    have h (u : Fin R) (y : Site) : (∫ p, f u y p ∂Haar) = ∫ p, f t x p ∂Haar :=
      integral_temporalCornerDefect_translate β u t y x
    simp_rw [h]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_prod,
      nsmul_eq_mul, Nat.cast_mul]
    ring
  rw [hInt]
  refine integral_mono
    (hsum.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (htotal.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun p => ?_
  dsimp only [f]
  simp_rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_temporalCornerDefect_le_total p) (Real.exp_pos _).le

#print axioms temporalCornerDefect_mul_volume_le_total

end

end MathIR.YM.SU2PeriodicPlaquetteAveraging
