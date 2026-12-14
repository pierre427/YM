import MathIR.YM.SU2WilsonTiltTranslation
import MathIR.YM.SU2OrderedPathDisintegration

/-!
# Ordered SU(2) path multiplication under the Wilson conditional law
-/

set_option autoImplicit false

noncomputable section

namespace MathIR.YM.SU2WilsonOrderedPathLaw

open MeasureTheory
open scoped ENNReal
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.SU2WilsonTiltProduct
open MathIR.YM.SU2WilsonTiltTranslation
open MathIR.YM.SU2BipartiteDecimationTwoScaleMixing

/-- Multiplication in path order over a finite tuple. -/
def orderedMul : (n : ℕ) → (Fin n → SU2) → SU2
  | 0, _ => 1
  | n + 1, x => x 0 * orderedMul n (x ∘ Fin.succ)

theorem measurable_orderedMul : ∀ n, Measurable (orderedMul n)
  | 0 => measurable_const
  | n + 1 => (measurable_pi_apply 0).mul ((measurable_orderedMul n).comp
    (measurable_pi_lambda _ fun i => measurable_pi_apply i.succ))

def orderedLaw : (n : ℕ) → (Fin n → Measure SU2) → Measure SU2
  | 0, _ => Measure.dirac 1
  | n + 1, μ => μ 0 ∗ₘ orderedLaw n (μ ∘ Fin.succ)

instance orderedLaw_probability (n : ℕ) (μ : Fin n → Measure SU2)
    [∀ i, IsProbabilityMeasure (μ i)] : IsProbabilityMeasure (orderedLaw n μ) := by
  induction n with
  | zero => exact Measure.dirac.isProbabilityMeasure
  | succ n ih =>
    haveI : ∀ i : Fin n, IsProbabilityMeasure ((μ ∘ Fin.succ) i) :=
      fun i => (inferInstance : IsProbabilityMeasure (μ i.succ))
    haveI := ih (μ ∘ Fin.succ)
    change IsProbabilityMeasure (μ 0 ∗ₘ orderedLaw n (μ ∘ Fin.succ))
    infer_instance

theorem map_pi_orderedMul (n : ℕ) (μ : Fin n → Measure SU2)
    [∀ i, IsProbabilityMeasure (μ i)] :
    (Measure.pi μ).map (orderedMul n) = orderedLaw n μ := by
  induction n with
  | zero =>
    change (Measure.pi μ).map (fun _ => (1 : SU2)) = Measure.dirac 1
    simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => SU2) 0
    let ν : Measure (Fin n → SU2) := Measure.pi (μ ∘ Fin.succ)
    have hE : (Measure.pi μ).map e = (μ 0).prod ν := by
      exact (measurePreserving_piFinSuccAbove μ 0).map_eq
    have hfun : orderedMul (n + 1) = (fun p : SU2 × (Fin n → SU2) =>
        p.1 * orderedMul n p.2) ∘ e := by
      funext x
      rfl
    have hm : Measurable (fun p : SU2 × (Fin n → SU2) => p.1 * orderedMul n p.2) :=
      measurable_fst.mul ((measurable_orderedMul n).comp measurable_snd)
    haveI : ∀ i : Fin n, IsProbabilityMeasure ((μ ∘ Fin.succ) i) :=
      fun i => (inferInstance : IsProbabilityMeasure (μ i.succ))
    rw [hfun, ← Measure.map_map hm e.measurable, hE, orderedLaw, ← ih (μ ∘ Fin.succ)]
    change ((μ 0).prod ν).map (fun p : SU2 × (Fin n → SU2) => p.1 * orderedMul n p.2) =
      ((μ 0).prod (ν.map (orderedMul n))).map (fun p : SU2 × SU2 => p.1 * p.2)
    have hP := Measure.map_prod_map (μ 0) ν measurable_id (measurable_orderedMul n)
    rw [Measure.map_id] at hP
    have hm' : Measurable (fun p : SU2 × SU2 => p.1 * p.2) :=
      measurable_fst.mul measurable_snd
    rw [hP, Measure.map_map hm' (measurable_id.prodMap (measurable_orderedMul n))]
    rfl

instance orderedTilt_probability (n : ℕ) (z : Fin n → ℝ) :
    IsProbabilityMeasure (orderedLaw n (tiltLaw ∘ z)) :=
  @orderedLaw_probability n (tiltLaw ∘ z) (fun i => tiltLaw_probability (z i))

theorem orderedTilt_comm (n : ℕ) (z : Fin n → ℝ) (a : SU2) :
    orderedLaw n (tiltLaw ∘ z) ∗ₘ Measure.dirac a =
      Measure.dirac a ∗ₘ orderedLaw n (tiltLaw ∘ z) := by
  induction n with
  | zero => simp [orderedLaw]
  | succ n ih =>
    change ((tiltLaw (z 0)) ∗ₘ orderedLaw n (tiltLaw ∘ (z ∘ Fin.succ))) ∗ₘ Measure.dirac a = _
    rw [Measure.mconv_assoc, ih (z ∘ Fin.succ), ← Measure.mconv_assoc,
      tiltLaw_dirac_comm, Measure.mconv_assoc]
    rfl

theorem orderedShiftedTilt_eq (n : ℕ) (z : Fin n → ℝ) (a : Fin n → SU2) :
    orderedLaw n (fun i => Measure.dirac (a i) ∗ₘ tiltLaw (z i)) =
      Measure.dirac (orderedMul n a) ∗ₘ orderedLaw n (tiltLaw ∘ z) := by
  induction n with
  | zero => simp [orderedLaw, orderedMul]
  | succ n ih =>
    change (Measure.dirac (a 0) ∗ₘ tiltLaw (z 0)) ∗ₘ
      orderedLaw n (fun i => Measure.dirac (a i.succ) ∗ₘ tiltLaw (z i.succ)) = _
    have hh : orderedLaw n (fun i => Measure.dirac (a i.succ) ∗ₘ tiltLaw (z i.succ)) =
        Measure.dirac (orderedMul n (a ∘ Fin.succ)) ∗ₘ orderedLaw n (tiltLaw ∘ (z ∘ Fin.succ)) :=
      ih (z ∘ Fin.succ) (a ∘ Fin.succ)
    rw [hh]
    let b := orderedMul n (a ∘ Fin.succ)
    let D := orderedLaw n (tiltLaw ∘ (z ∘ Fin.succ))
    change (Measure.dirac (a 0) ∗ₘ tiltLaw (z 0)) ∗ₘ (Measure.dirac b ∗ₘ D) =
      Measure.dirac (a 0 * b) ∗ₘ (tiltLaw (z 0) ∗ₘ D)
    calc
      _ = Measure.dirac (a 0) ∗ₘ ((tiltLaw (z 0) ∗ₘ Measure.dirac b) ∗ₘ D) := by
        rw [Measure.mconv_assoc (Measure.dirac (a 0)), Measure.mconv_assoc (tiltLaw (z 0))]
      _ = _ := by
        rw [tiltLaw_dirac_comm, Measure.mconv_assoc (Measure.dirac b),
          ← Measure.mconv_assoc (Measure.dirac (a 0)), Measure.dirac_mconv_dirac]

theorem orderedTilt_productLaw (n : ℕ) (z : Fin (n + 1) → ℝ) :
    orderedLaw (n + 1) (tiltLaw ∘ z) = productLaw (z 0) (List.ofFn (z ∘ Fin.succ)) := by
  induction n with
  | zero => simp [orderedLaw, productLaw, Function.comp_def]
  | succ n ih =>
    rw [List.ofFn_succ, productLaw]
    change tiltLaw (z 0) ∗ₘ orderedLaw (n + 1) (tiltLaw ∘ (z ∘ Fin.succ)) = _
    have hh := ih (z ∘ Fin.succ)
    exact congrArg (fun m => tiltLaw (z 0) ∗ₘ m) hh

private theorem orderedTilt_productLaw_cast {m n : ℕ} (h : m = n + 1) (z : Fin m → ℝ) :
    orderedLaw m (tiltLaw ∘ z) =
      productLaw (z (Fin.cast h.symm 0)) (List.ofFn (fun j : Fin n => z (Fin.cast h.symm j.succ))) := by
  subst m
  exact orderedTilt_productLaw n z

/-- An actual oriented path evaluates by multiplying its link matrices in
list order. The Boolean flag uses the positive orientation when true. -/
def pathHolonomy {L : Type*} (U : L → SU2) (path : List (L × Bool)) : SU2 :=
  (path.map fun e => oriented e.2 (U e.1)).prod

theorem measurable_pathHolonomy {L : Type*} (path : List (L × Bool)) :
    Measurable (fun U : L → SU2 => pathHolonomy U path) := by
  induction path with
  | nil => exact measurable_const
  | cons e es ih =>
    exact ((measurable_oriented e.2).comp (measurable_pi_apply e.1)).mul ih

private structure Factor {L : Type*} (I : Finset L) where
  before : SU2
  link : {e : L // e ∈ I}
  forward : Bool

private def prependFixed {L : Type*} {I : Finset L} (g : SU2) :
    List (Factor I) × SU2 → List (Factor I) × SU2
  | ([], c) => ([], g * c)
  | (f :: fs, c) => ({ f with before := g * f.before } :: fs, c)

private def splitPath {L : Type*} [DecidableEq L] (I : Finset L)
    (U : {e : L // e ∉ I} → SU2) : List (L × Bool) → List (Factor I) × SU2
  | [] => ([], 1)
  | e :: es =>
    let tail := splitPath I U es
    if he : e.1 ∈ I then
      (⟨1, ⟨e.1, he⟩, e.2⟩ :: tail.1, tail.2)
    else prependFixed (oriented e.2 (U ⟨e.1, he⟩)) tail

private def factorValue {L : Type*} {I : Finset L} (x : {e : L // e ∈ I} → SU2)
    (f : Factor I) : SU2 :=
  f.before * oriented f.forward (x f.link)

private theorem eval_splitPath {L : Type*} [DecidableEq L] (I : Finset L)
    (U : {e : L // e ∉ I} → SU2) (x : {e : L // e ∈ I} → SU2) (path : List (L × Bool)) :
    pathHolonomy (mergeConfig I U x) path =
      ((splitPath I U path).1.map (factorValue x)).prod * (splitPath I U path).2 := by
  induction path with
  | nil => simp [pathHolonomy, splitPath]
  | cons e es ih =>
    change oriented e.2 (mergeConfig I U x e.1) * pathHolonomy (mergeConfig I U x) es = _
    rw [ih]
    by_cases he : e.1 ∈ I
    · simp [splitPath, factorValue, mergeConfig, he, mul_assoc]
    · rcases htail : splitPath I U es with ⟨fs, c⟩
      cases fs <;> simp [splitPath, he, htail, prependFixed, factorValue, mergeConfig, mul_assoc]

private theorem labels_splitPath {L : Type*} [DecidableEq L] (I : Finset L)
    (U : {e : L // e ∉ I} → SU2) (path : List (L × Bool)) :
    (splitPath I U path).1.map (fun f => f.link.val) =
      (path.map Prod.fst).filter (fun e => decide (e ∈ I)) := by
  induction path with
  | nil => rfl
  | cons e es ih =>
    by_cases he : e.1 ∈ I
    · simp [splitPath, he, ih]
    · rcases htail : splitPath I U es with ⟨fs, c⟩
      cases fs <;> simpa [splitPath, htail, prependFixed, he] using ih

private theorem factor_order_bijective {L : Type*} [DecidableEq L] (I : Finset L)
    (U : {e : L // e ∉ I} → SU2) (path : List (L × Bool))
    (hOnce : ∀ e ∈ I, (path.map Prod.fst).count e = 1) :
    Function.Bijective (fun j : Fin (splitPath I U path).1.length =>
      ((splitPath I U path).1.get j).link) := by
  let fs := (splitPath I U path).1
  have hn : (fs.map (fun f => f.link.val)).Nodup := by
    rw [show fs.map (fun f => f.link.val) = _ from labels_splitPath I U path]
    refine List.nodup_iff_count_le_one.mpr fun e => ?_
    by_cases he : e ∈ I
    · rw [List.count_filter (by simpa using he), hOnce e he]
    · have hn : e ∉ (path.map Prod.fst).filter (fun e => decide (e ∈ I)) := by
        simp [List.mem_filter, he]
      simp [List.count_eq_zero.mpr hn]
  constructor
  · intro i j h
    let i' : Fin (fs.map (fun f => f.link.val)).length := ⟨i.val, by simpa only [List.length_map] using i.isLt⟩
    let j' : Fin (fs.map (fun f => f.link.val)).length := ⟨j.val, by simpa only [List.length_map] using j.isLt⟩
    have h' : (fs.map (fun f => f.link.val)).get i' =
        (fs.map (fun f => f.link.val)).get j' := by
      simpa [i', j', fs] using congrArg Subtype.val h
    have hidx : i' = j' := List.nodup_iff_injective_get.mp hn h'
    exact Fin.ext (congrArg (fun k => k.val) hidx)
  · intro e
    have he : e.val ∈ fs.map (fun f => f.link.val) := by
      change e.val ∈ (splitPath I U path).1.map _
      rw [labels_splitPath, List.mem_filter]
      exact ⟨List.count_pos_iff.mp (by rw [hOnce _ e.property]; decide), by simp⟩
    obtain ⟨f, hf, hfe⟩ := List.mem_map.mp he
    obtain ⟨j, hget⟩ := List.mem_iff_get.mp hf
    refine ⟨j, Subtype.ext ?_⟩
    exact (congrArg (fun f : Factor I => f.link.val) hget).trans hfe

private theorem orderedMul_eq_list_prod (n : ℕ) (f : Fin n → SU2) :
    orderedMul n f = (List.ofFn f).prod := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [orderedMul, List.ofFn_succ, List.prod_cons, ih]
    rfl

theorem map_oriented_product {n : ℕ} (μ : Fin n → Measure SU2)
    [∀ i, IsProbabilityMeasure (μ i)] (a c : Fin n → SU2) (forward : Fin n → Bool)
    (z : Fin n → ℝ) (hμ : ∀ i, μ i = Measure.dirac (a i) ∗ₘ tiltLaw (z i)) :
    (Measure.pi μ).map (fun x => orderedMul n (fun i => c i * oriented (forward i) (x i))) =
      Measure.dirac (orderedMul n (fun i => c i * oriented (forward i) (a i))) ∗ₘ
        orderedLaw n (tiltLaw ∘ z) := by
  let F (i : Fin n) (u : SU2) := c i * oriented (forward i) u
  have hF (i : Fin n) : Measurable (F i) := measurable_const.mul (measurable_oriented _)
  have hFmap (i : Fin n) : (μ i).map (F i) =
      Measure.dirac (c i * oriented (forward i) (a i)) ∗ₘ tiltLaw (z i) := by
    rw [hμ i]
    exact map_oriented_shiftedTilt (z i) (a i) (c i) (forward i)
  haveI (i : Fin n) : IsProbabilityMeasure ((μ i).map (F i)) := by rw [hFmap]; infer_instance
  change (Measure.pi μ).map (orderedMul n ∘ fun x i => F i (x i)) = _
  have hm : Measurable (fun (x : Fin n → SU2) i => F i (x i)) :=
    measurable_pi_lambda _ fun i => (hF i).comp (measurable_pi_apply i)
  rw [← Measure.map_map (measurable_orderedMul n) hm,
    Measure.pi_map_pi (fun i => (hF i).aemeasurable), map_pi_orderedMul]
  simp_rw [hFmap]
  exact orderedShiftedTilt_eq n z (fun i => c i * oriented (forward i) (a i))

/-- The product link kernel pushed through the oriented path has a Haar
density with the all-spin error when each selected link occurs once in the
path and in its incident plaquettes. This kernel gives the Wilson conditional
law for a plaquette-independent selection. Fixed links can occur repeatedly. -/
theorem map_bipartiteCondKernel_pathHolonomy {V L : Type*} [Fintype L] [DecidableEq L]
    {src dst : L → V} (P : Finset (Plaq src dst)) (I : Finset L)
    (U : {e : L // e ∉ I} → SU2) (path : List (L × Bool)) {β : ℝ}
    (hb : 0 ≤ β) (hI : I.Nonempty)
    (ho : ∀ e ∈ I, (path.map Prod.fst).count e = 1)
    (hd : ∀ e ∈ I, (incPlaqs P e).card ≤ 6)
    (hs : ∀ e ∈ I, ∀ p ∈ incPlaqs P e, PlaqContainsOnce e p) :
    ∃ ρ : SU2 → ℝ, Measurable ρ ∧ (∀ u, 0 ≤ ρ u) ∧
      (bipartiteCondKernel β P I U).map (fun x => pathHolonomy x path) =
        su2Haar.withDensity (fun u => ENNReal.ofReal (ρ u)) ∧
      (∀ u, |ρ u - 1| ≤ readoutError (readoutRate β ^ I.card)) ∧
      ∃ (a b : SU2) (z : ℝ) (zs : List ℝ), zs.length + 1 = I.card ∧
        (∀ t ∈ z :: zs, 0 ≤ t ∧ t ≤ 6 * β) ∧
        ρ = productDensity z zs ∘ (MeasurableEquiv.mulLeft a |>.trans (MeasurableEquiv.mulRight b)).symm := by
  classical
  let fs := (splitPath I U path).1
  let tail := (splitPath I U path).2
  let e : Fin fs.length ≃ {l : L // l ∈ I} :=
    Equiv.ofBijective (fun j => (fs.get j).link) (factor_order_bijective I U path ho)
  let μ (j : {l : L // l ∈ I}) := singleLinkCondMeasure β P I j.val U
  have hlen : fs.length = I.card := by
    simpa using Fintype.card_congr e
  let c (j : Fin fs.length) := (fs.get j).before
  let forward (j : Fin fs.length) := (fs.get j).forward
  have hV (x : {l : L // l ∈ I} → SU2) :
      pathHolonomy (mergeConfig I U x) path =
        orderedMul fs.length (fun j => c j * oriented (forward j) (x (e j))) * tail := by
    rw [eval_splitPath, orderedMul_eq_list_prod]
    change (fs.map (factorValue x)).prod * tail =
      (List.ofFn (fun j => factorValue x (fs.get j))).prod * tail
    exact congrArg (fun ss : List SU2 => ss.prod * tail) (List.ofFn_getElem_eq_map fs (factorValue x)).symm
  have hm : Measurable (fun x : {l : L // l ∈ I} → SU2 => mergeConfig I U x) := by
    apply measurable_pi_lambda
    intro i
    by_cases hi : i ∈ I
    · rw [show (fun x : {l : L // l ∈ I} → SU2 => mergeConfig I U x i) =
        (fun x : {l : L // l ∈ I} → SU2 => x ⟨i, hi⟩) by funext x; exact dif_pos hi]
      exact measurable_pi_apply (⟨i, hi⟩ : {l : L // l ∈ I})
    · simp [mergeConfig, hi]
  have hre : Measurable (fun x : {l : L // l ∈ I} → SU2 => fun j => x (e j)) :=
    measurable_pi_lambda _ fun j => measurable_pi_apply (e j)
  have hrel : (Measure.pi μ).map (fun x => fun j => x (e j)) =
      Measure.pi (fun j => μ (e j)) :=
    ((measurePreserving_piCongrLeft (α := fun _ => SU2) μ e).symm _).map_eq
  have hw (j : Fin fs.length) := singleLinkCondMeasure_eq_shiftedTilt
    P I (e j).val U hb (hd _ (e j).property) (hs _ (e j).property)
  choose a z hcap hshift using hw
  let A := orderedMul fs.length (fun j => c j * oriented (forward j) (a j))
  have hsample : (bipartiteCondKernel β P I U).map (fun x => pathHolonomy x path) =
      ((Measure.dirac A) ∗ₘ orderedLaw fs.length (tiltLaw ∘ z)).map (fun u => u * tail) := by
    let f (x : Fin fs.length → SU2) :=
      orderedMul fs.length (fun j => c j * oriented (forward j) (x j))
    have hf : Measurable f := (measurable_orderedMul fs.length).comp
      (measurable_pi_lambda _ fun j => measurable_const.mul
        ((measurable_oriented (forward j)).comp (measurable_pi_apply j)))
    unfold bipartiteCondKernel
    rw [Measure.map_map (measurable_pathHolonomy path) hm]
    change (Measure.pi μ).map (fun x => pathHolonomy (mergeConfig I U x) path) = _
    simp_rw [hV]
    change (Measure.pi μ).map (((fun u : SU2 => u * tail) ∘ f) ∘ (fun x j => x (e j))) = _
    have hr : Measurable (fun u : SU2 => u * tail) := measurable_id.mul_const _
    rw [← Measure.map_map (hr.comp hf) hre, hrel, ← Measure.map_map hr hf]
    have hx : (Measure.pi (fun j => μ (e j))).map f =
        Measure.dirac A ∗ₘ orderedLaw fs.length (tiltLaw ∘ z) :=
      map_oriented_product (fun j => μ (e j)) a c forward z hshift
    rw [hx]
  have hlenpos : 0 < fs.length := hlen ▸ Finset.card_pos.mpr hI
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hlenpos.ne'
  -- The nonempty product is converted to the length-indexed central density.
  let zz (j : Fin (n + 1)) : ℝ := z (Fin.cast hn.symm j)
  have hz : ∀ t ∈ zz 0 :: List.ofFn (zz ∘ Fin.succ), 0 ≤ t ∧ t ≤ 6 * β := by
    intro t ht
    have hlist : List.ofFn zz = zz 0 :: List.ofFn (zz ∘ Fin.succ) := List.ofFn_succ
    rw [← hlist] at ht
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    exact hcap _
  have hL : orderedLaw fs.length (tiltLaw ∘ z) =
      productLaw (zz 0) (List.ofFn (zz ∘ Fin.succ)) :=
    orderedTilt_productLaw_cast hn z
  let T := MeasurableEquiv.mulLeft A |>.trans (MeasurableEquiv.mulRight tail)
  have hT : MeasurePreserving T su2Haar su2Haar :=
    (measurePreserving_mul_right tail).comp (measurePreserving_mul_left A)
  let d := productDensity (zz 0) (List.ofFn (zz ∘ Fin.succ))
  have hcard : (List.ofFn (zz ∘ Fin.succ)).length + 1 = I.card := by
    simpa using hn.symm.trans hlen
  refine ⟨d ∘ T.symm, (measurable_productDensity _ _).comp T.symm.measurable,
    fun u => productDensity_nonneg _ _ _, ?_, ?_, A, tail, zz 0, List.ofFn (zz ∘ Fin.succ), hcard, hz, rfl⟩
  · rw [hsample, Measure.dirac_mconv, hL, productLaw_eq_withDensity hb _ _ hz,
      Measure.map_map (show Measurable (fun u : SU2 => u * tail) from measurable_id.mul_const _)
        (show Measurable (fun u : SU2 => A * u) from measurable_const.mul measurable_id)]
    exact map_haar_withDensity T hT (fun u => ENNReal.ofReal (d u))
      (measurable_productDensity _ _).ennreal_ofReal
  · intro u
    have hbnd := abs_productDensity_sub_one_le hb (zz 0) (List.ofFn (zz ∘ Fin.succ)) hz (T.symm u)
    rw [hcard] at hbnd
    exact hbnd

#print axioms map_pi_orderedMul
#print axioms orderedShiftedTilt_eq
#print axioms map_bipartiteCondKernel_pathHolonomy

end MathIR.YM.SU2WilsonOrderedPathLaw
