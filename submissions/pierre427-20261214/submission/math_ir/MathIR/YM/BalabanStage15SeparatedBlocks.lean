/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import MathIR.YM.BalabanStage15RealDLR

/-!
# Exact action factorization for separated block fillings

No plaquette can contain links based in both separated blocks. The mixed
rectangle of Wilson actions therefore vanishes, for every fixed exterior
and coarse field, before any Gaussian approximation.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace MathIR.YM.BalabanStage15SeparatedBlocks

open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage3BackgroundField
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage7
open MathIR.YM.BalabanStage8
open MathIR.YM.BalabanStage10
open MathIR.YM.BalabanStage12
open MathIR.YM.BalabanStage15
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar

variable {d s N : ℕ} [NeZero s] [NeZero N]

/-- If two changed blocks cannot touch the same plaquette, the four action
values have zero mixed difference. -/
theorem wilsonDev_rectangle_of_separated {q r : Block d N} (hSep : ¬ InCollar q r)
    (W₀₀ W₁₀ W₀₁ W₁₁ : Link d s N → SU2)
    (hq₀ : ∀ ℓ, blk ℓ.1 ≠ q → W₁₀ ℓ = W₀₀ ℓ)
    (hq₁ : ∀ ℓ, blk ℓ.1 ≠ q → W₁₁ ℓ = W₀₁ ℓ)
    (hr₀ : ∀ ℓ, blk ℓ.1 ≠ r → W₀₁ ℓ = W₀₀ ℓ)
    (hr₁ : ∀ ℓ, blk ℓ.1 ≠ r → W₁₁ ℓ = W₁₀ ℓ) :
    wilsonDev W₁₁ + wilsonDev W₀₀ = wilsonDev W₁₀ + wilsonDev W₀₁ := by
  classical
  simp only [wilsonDev, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ =>
    Finset.sum_congr rfl fun ν _ => ?_
  by_cases hq : ∃ t : Fin 4, blk (linkPos x μ ν t).1 = q
  · obtain ⟨t, ht⟩ := hq
    have hr (u : Fin 4) : blk (linkPos x μ ν u).1 ≠ r := by
      intro h
      have hc := collar_of_plaq q x μ ν t u ht
      rw [h] at hc
      exact hSep hc
    have h₁ := plaqT_congr W₁₁ W₁₀ x μ ν fun u => hr₁ _ (hr u)
    have h₀ := plaqT_congr W₀₁ W₀₀ x μ ν fun u => hr₀ _ (hr u)
    rw [h₁, h₀]
  · have hn (u : Fin 4) : blk (linkPos x μ ν u).1 ≠ q := fun h => hq ⟨u, h⟩
    have h₁ := plaqT_congr W₁₁ W₀₁ x μ ν fun u => hq₁ _ (hn u)
    have h₀ := plaqT_congr W₁₀ W₀₀ x μ ν fun u => hq₀ _ (hn u)
    rw [h₁, h₀, add_comm]

/-- Join two block fillings on the free variables of their union. -/
noncomputable def twoBlockFill (q r : Block d N) (a : BL d s N q → SU2)
    (b : BL d s N r → SU2) : RL d s N ({q, r} : Finset (Block d N)) → SU2 := by
  classical
  intro c
  exact if h : blk c.1.1.1.1 = q then a ⟨c.1, h⟩
    else b ⟨c.1, (Finset.mem_insert.mp c.2).resolve_left h |> Finset.mem_singleton.mp⟩

private theorem mergeR_paired_congr (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (a a' : RL d s N R → SU2) (e : XL d s N R → SU2) (ℓ : Link d s N)
    (h : ∀ c : RL d s N R, c.1.1.1 = ℓ → a c = a' c) :
    mergeR v R a e ℓ = mergeR v R a' e ℓ := by
  classical
  by_cases hf : IsFree ℓ
  · unfold mergeR
    rw [setAx_of_not _ _ hf.2, setAx_of_not _ _ hf.2, freeCfg_free _ hf, freeCfg_free _ hf]
    by_cases hm : blk ℓ.1 ∈ R
    · simp only [eSplitR, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_pos hm]
      exact h ⟨⟨⟨ℓ, hf.1⟩, hf.2⟩, hm⟩ rfl
    · simp only [eSplitR, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_neg hm]
  · by_cases ht : IsTree ℓ
    · unfold mergeR
      rw [setAx_of_tree _ _ ht, setAx_of_tree _ _ ht, freeCfg_tree _ _ ht, freeCfg_tree _ _ ht]
    · have ha : IsAx ℓ := by
        by_contra hn
        exact hf ⟨ht, hn⟩
      obtain ⟨qμ, rfl⟩ := ha
      simp only [mergeR, setAx_axLink]

/-- The separated region's Wilson action is additively separable in the
two fillings, relative to any two reference fillings. -/
theorem wilsonDev_twoBlockFill_rectangle (v : Block d N × Fin d → SU2)
    (q r : Block d N) (hSep : ¬ InCollar q r)
    (a a₀ : BL d s N q → SU2) (b b₀ : BL d s N r → SU2)
    (e : XL d s N ({q, r} : Finset (Block d N)) → SU2) :
    let W := fun x y => mergeR v {q, r} (twoBlockFill q r x y) e
    wilsonDev (W a b) + wilsonDev (W a₀ b₀) =
      wilsonDev (W a b₀) + wilsonDev (W a₀ b) := by
  classical
  dsimp only
  let W := fun x y => mergeR v {q, r} (twoBlockFill q r x y) e
  have hQ (x x' : BL d s N q → SU2) (y : BL d s N r → SU2)
      (ℓ : Link d s N) (hℓ : blk ℓ.1 ≠ q) : W x y ℓ = W x' y ℓ := by
    refine mergeR_paired_congr v _ _ _ e ℓ fun c hc => ?_
    have hn : blk c.1.1.1.1 ≠ q := fun he => hℓ ((congrArg (fun l : Link d s N => blk l.1) hc).symm.trans he)
    simp only [twoBlockFill, dif_neg hn]
  have hR (x : BL d s N q → SU2) (y y' : BL d s N r → SU2)
      (ℓ : Link d s N) (hℓ : blk ℓ.1 ≠ r) : W x y ℓ = W x y' ℓ := by
    refine mergeR_paired_congr v _ _ _ e ℓ fun c hc => ?_
    have hq : blk c.1.1.1.1 = q := by
      have hn : blk c.1.1.1.1 ≠ r := fun he => hℓ
        ((congrArg (fun l : Link d s N => blk l.1) hc).symm.trans he)
      exact (Finset.mem_insert.mp c.2).resolve_right (fun h => hn (Finset.mem_singleton.mp h))
    simp only [twoBlockFill, dif_pos hq]
  exact wilsonDev_rectangle_of_separated hSep (W a₀ b₀) (W a b₀) (W a₀ b) (W a b)
    (hQ a a₀ b₀) (hQ a a₀ b) (hR a₀ b b₀) (hR a b b₀)

/-- Exact multiplicative rectangle for the two-block Boltzmann weights. -/
theorem boltz_twoBlockFill_rectangle (β : ℝ) (v : Block d N × Fin d → SU2)
    (q r : Block d N) (hSep : ¬ InCollar q r)
    (a a₀ : BL d s N q → SU2) (b b₀ : BL d s N r → SU2)
    (e : XL d s N ({q, r} : Finset (Block d N)) → SU2) :
    let W := fun x y => mergeR v {q, r} (twoBlockFill q r x y) e
    boltz β (W a b) * boltz β (W a₀ b₀) = boltz β (W a b₀) * boltz β (W a₀ b) := by
  dsimp only
  simp only [boltz, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
    ← neg_add, ← mul_add]
  rw [wilsonDev_twoBlockFill_rectangle v q r hSep a a₀ b b₀ e]

private noncomputable def twoBlockIndexEquiv (q r : Block d N) (hqr : q ≠ r) :
    BL d s N q ⊕ BL d s N r ≃ RL d s N ({q, r} : Finset (Block d N)) := by
  classical
  exact {
    toFun := Sum.elim
      (fun a => ⟨a.1, Finset.mem_insert.mpr (Or.inl a.2)⟩)
      (fun b => ⟨b.1, Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr b.2))⟩)
    invFun := fun c =>
      if h : blk c.1.1.1.1 = q then Sum.inl ⟨c.1, h⟩
      else Sum.inr ⟨c.1, Finset.mem_singleton.mp ((Finset.mem_insert.mp c.2).resolve_left h)⟩
    left_inv := by
      intro z
      rcases z with a | b
      · simp only [Sum.elim_inl, dif_pos a.2]
      · have hb : blk b.1.1.1.1 ≠ q := fun h => hqr (h.symm.trans b.2)
        simp only [Sum.elim_inr, dif_neg hb]
    right_inv := by
      intro c
      by_cases hc : blk c.1.1.1.1 = q
      · simp only [dif_pos hc, Sum.elim_inl]
      · simp only [dif_neg hc, Sum.elim_inr]
  }

/-- Joining the two fillings is a measure-preserving reindexing of the
independent Haar product on the block links. -/
theorem measurePreserving_twoBlockFill (q r : Block d N) (hqr : q ≠ r) :
    MeasurePreserving (fun z : (BL d s N q → SU2) × (BL d s N r → SU2) =>
      twoBlockFill q r z.1 z.2)
      ((prodHaar (BL d s N q)).prod (prodHaar (BL d s N r)))
      (prodHaar (RL d s N ({q, r} : Finset (Block d N)))) := by
  classical
  let E := twoBlockIndexEquiv (d := d) (s := s) (N := N) q r hqr
  have h := (measurePreserving_piCongrLeft
    (fun _ : RL d s N ({q, r} : Finset (Block d N)) => su2Haar) E).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : BL d s N q ⊕ BL d s N r => su2Haar))
  convert h using 1
  · funext z c
    let C := (MeasurableEquiv.sumPiEquivProdPi (fun _ : BL d s N q ⊕ BL d s N r => SU2)).symm z
    have hEval := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => SU2) E C (E.symm c)
    rw [E.apply_symm_apply] at hEval
    rw [Function.comp_apply, hEval]
    by_cases hc : blk c.1.1.1.1 = q
    · simp [twoBlockFill, E, twoBlockIndexEquiv, hc, C, MeasurableEquiv.sumPiEquivProdPi]
    · simp [twoBlockFill, E, twoBlockIndexEquiv, hc, C, MeasurableEquiv.sumPiEquivProdPi]
  · rfl
  · rfl

private noncomputable def normalizedDensity {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ≥0∞) : Measure X :=
  (∫⁻ x, f x ∂μ)⁻¹ • μ.withDensity f

private theorem map_normalizedDensity_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {T : X → Y} (hT : MeasurePreserving T μ ν)
    {f : Y → ℝ≥0∞} (hf : Measurable f) :
    (normalizedDensity μ (f ∘ T)).map T = normalizedDensity ν f := by
  have hMass : (∫⁻ x, (f ∘ T) x ∂μ) = ∫⁻ y, f y ∂ν := by
    rw [← hT.map_eq, lintegral_map hf hT.measurable]
    rfl
  have hMap : (μ.withDensity (f ∘ T)).map T = ν.withDensity f := by
    ext S hS
    rw [Measure.map_apply hT.measurable hS,
      withDensity_apply _ (hT.measurable hS), withDensity_apply _ hS,
      ← lintegral_indicator (hT.measurable hS), ← lintegral_indicator hS,
      ← hT.map_eq, lintegral_map (hf.indicator hS) hT.measurable]
    exact lintegral_congr fun x => by
      by_cases hx : T x ∈ S
      · have hx' : x ∈ T ⁻¹' S := hx
        rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx]
        rfl
      · have hx' : x ∉ T ⁻¹' S := hx
        rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
  rw [normalizedDensity, normalizedDensity, Measure.map_smul, hMap, hMass]

private theorem normalizedDensity_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X → ℝ≥0∞} {g : Y → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hf0 : (∫⁻ x, f x ∂μ) ≠ 0) (hft : (∫⁻ x, f x ∂μ) ≠ ⊤)
    (_hgt : (∫⁻ y, g y ∂ν) ≠ ⊤) :
    normalizedDensity (μ.prod ν) (fun z => f z.1 * g z.2) =
      (normalizedDensity μ f).prod (normalizedDensity ν g) := by
  letI : IsFiniteMeasure (ν.withDensity g) := isFiniteMeasure_withDensity _hgt
  rw [normalizedDensity, normalizedDensity, normalizedDensity,
    lintegral_prod_mul hf.aemeasurable hg.aemeasurable, ENNReal.mul_inv (Or.inl hf0) (Or.inl hft),
    Measure.prod_smul_left, Measure.prod_smul_right,
    smul_smul, prod_withDensity hf hg]

private theorem normalizedDensity_const_mul {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℝ≥0∞} (hf : Measurable f) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    : normalizedDensity μ (fun x => c * f x) = normalizedDensity μ f := by
  change normalizedDensity μ (c • f) = _
  unfold normalizedDensity
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [lintegral_const_mul _ hf, ENNReal.mul_inv (Or.inl hc0) (Or.inl hct),
    withDensity_smul _ hf, smul_smul]
  have hNorm : c⁻¹ * (∫⁻ x, f x ∂μ)⁻¹ * c = (∫⁻ x, f x ∂μ)⁻¹ := calc
    _ = (∫⁻ x, f x ∂μ)⁻¹ * (c⁻¹ * c) := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel hc0 hct, mul_one]
  rw [hNorm]

private theorem boltzMass_bounds {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (β : ℝ) (W : X → (Link d s N → SU2)) :
    (∫⁻ x, boltz β (W x) ∂μ) ≠ 0 ∧ (∫⁻ x, boltz β (W x) ∂μ) ≠ ⊤ := by
  constructor
  · refine (lt_of_lt_of_le ?_ (lintegral_mono fun x => (boltz_bounds β (W x)).1)).ne'
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  · refine (lt_of_le_of_lt (lintegral_mono fun x => (boltz_bounds β (W x)).2) ?_).ne
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top

private theorem normalizedDensity_map_eq_prod_of_rectangle {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ρ : Measure Z} {T : X × Y → Z} (hT : MeasurePreserving T (μ.prod ν) ρ)
    {w : Z → ℝ≥0∞} (hw : Measurable w) (x₀ : X) (y₀ : Y)
    (hBase0 : w (T (x₀, y₀)) ≠ 0) (hBaset : w (T (x₀, y₀)) ≠ ⊤)
    (hf0 : (∫⁻ x, w (T (x, y₀)) ∂μ) ≠ 0)
    (hft : (∫⁻ x, w (T (x, y₀)) ∂μ) ≠ ⊤)
    (hgt : (∫⁻ y, w (T (x₀, y)) ∂ν) ≠ ⊤)
    (hRect : ∀ x y, w (T (x, y)) * w (T (x₀, y₀)) = w (T (x, y₀)) * w (T (x₀, y))) :
    normalizedDensity ρ w =
      ((normalizedDensity μ (fun x => w (T (x, y₀)))).prod
        (normalizedDensity ν (fun y => w (T (x₀, y))))).map T := by
  let f : X → ℝ≥0∞ := fun x => w (T (x, y₀))
  let g : Y → ℝ≥0∞ := fun y => w (T (x₀, y))
  let c := (w (T (x₀, y₀)))⁻¹
  have hW : Measurable (w ∘ T) := hw.comp hT.measurable
  have hf : Measurable f := hW.comp (measurable_id.prodMk measurable_const)
  have hg : Measurable g := hW.comp (measurable_const.prodMk measurable_id)
  have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.mpr hBaset
  have hct : c ≠ ⊤ := ENNReal.inv_ne_top.mpr hBase0
  have hFact : w ∘ T = fun z => c * (f z.1 * g z.2) := by
    funext z
    have h : w (T z) * w (T (x₀, y₀)) = f z.1 * g z.2 := by
      simpa only [Prod.mk.eta] using hRect z.1 z.2
    change w (T z) = c * (f z.1 * g z.2)
    calc
      _ = (w (T z) * w (T (x₀, y₀))) * c := by
        rw [mul_assoc, show c = (w (T (x₀, y₀)))⁻¹ from rfl,
          ENNReal.mul_inv_cancel hBase0 hBaset, mul_one]
      _ = _ := by rw [h, mul_comm]
  have hProduct : Measurable (fun z : X × Y => f z.1 * g z.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have hNorm : normalizedDensity (μ.prod ν) (w ∘ T) =
      (normalizedDensity μ f).prod (normalizedDensity ν g) := by
    rw [hFact, normalizedDensity_const_mul (μ.prod ν) hProduct hc0 hct]
    exact normalizedDensity_prod μ ν hf hg hf0 hft hgt
  calc
    normalizedDensity ρ w = (normalizedDensity (μ.prod ν) (w ∘ T)).map T :=
      (map_normalizedDensity_comp hT hw).symm
    _ = _ := congrArg (fun m : Measure (X × Y) => m.map T) hNorm

/-- The true Stage 15 two-block specification is the pushforward of two
independent normalized slice laws whenever the blocks share no plaquette.
The slice laws use the same pinned coarse field and the same regional exterior. -/
theorem specKR_twoBlock_eq_prod (β : ℝ) (v : Block d N × Fin d → SU2)
    (q r : Block d N) (hSep : ¬ InCollar q r)
    (a₀ : BL d s N q → SU2) (b₀ : BL d s N r → SU2)
    (e : XL d s N ({q, r} : Finset (Block d N)) → SU2) :
    let W (a : BL d s N q → SU2) (b : BL d s N r → SU2) :
      Link d s N → SU2 := mergeR v {q, r} (twoBlockFill q r a b) e
    let f := fun a => boltz β (W a b₀)
    let g := fun b => boltz β (W a₀ b)
    specKR β v {q, r} e =
      ((normalizedDensity (prodHaar (BL d s N q)) f).prod
        (normalizedDensity (prodHaar (BL d s N r)) g)).map
          (fun z => twoBlockFill q r z.1 z.2) := by
  let T := fun z : (BL d s N q → SU2) × (BL d s N r → SU2) => twoBlockFill q r z.1 z.2
  let V := fun a : RL d s N ({q, r} : Finset (Block d N)) → SU2 => boltz β (mergeR v {q, r} a e)
  let μ := prodHaar (BL d s N q)
  let ν := prodHaar (BL d s N r)
  have hqr : q ≠ r := by
    intro h
    subst r
    exact hSep fun i => Or.inl (sub_self _)
  have hT : MeasurePreserving T (μ.prod ν) (prodHaar (RL d s N ({q, r} : Finset (Block d N)))) :=
    measurePreserving_twoBlockFill q r hqr
  have hV : Measurable V := measurable_boltz_mergeR β v {q, r} e
  have hBase0 : V (T (a₀, b₀)) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hBaset : V (T (a₀, b₀)) ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨hf0, hft⟩ := boltzMass_bounds (μ := μ) β (fun a => mergeR v {q, r} (T (a, b₀)) e)
  obtain ⟨_, hgt⟩ := boltzMass_bounds (μ := ν) β (fun b => mergeR v {q, r} (T (a₀, b)) e)
  exact normalizedDensity_map_eq_prod_of_rectangle μ ν hT hV a₀ b₀ hBase0 hBaset hf0 hft hgt
    (fun a b => boltz_twoBlockFill_rectangle β v q r hSep a a₀ b b₀ e)

private theorem normalizedDensity_univ {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ≥0∞) (h0 : (∫⁻ x, f x ∂μ) ≠ 0) (ht : (∫⁻ x, f x ∂μ) ≠ ⊤) :
    normalizedDensity μ f Set.univ = 1 := by
  rw [normalizedDensity, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 ht

/-- The two-block regional conditional law is the image of a product of
probability measures via the canonical joining map. -/
theorem specKR_twoBlock_eq_prod_probability (β : ℝ) (v : Block d N × Fin d → SU2)
    (q r : Block d N) (hSep : ¬ InCollar q r)
    (e : XL d s N ({q, r} : Finset (Block d N)) → SU2) :
    ∃ (μ : Measure (BL d s N q → SU2)) (ν : Measure (BL d s N r → SU2)),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        specKR β v {q, r} e = (μ.prod ν).map (fun z => twoBlockFill q r z.1 z.2) := by
  let a₀ : BL d s N q → SU2 := fun _ => 1
  let b₀ : BL d s N r → SU2 := fun _ => 1
  let W := fun a b => mergeR v {q, r} (twoBlockFill q r a b) e
  let μ := prodHaar (BL d s N q)
  let ν := prodHaar (BL d s N r)
  let f := fun a => boltz β (W a b₀)
  let g := fun b => boltz β (W a₀ b)
  obtain ⟨hf0, hft⟩ := boltzMass_bounds (μ := μ) β (fun a => W a b₀)
  obtain ⟨hg0, hgt⟩ := boltzMass_bounds (μ := ν) β (fun b => W a₀ b)
  exact ⟨normalizedDensity μ f, normalizedDensity ν g,
    ⟨normalizedDensity_univ μ f hf0 hft⟩, ⟨normalizedDensity_univ ν g hg0 hgt⟩,
    specKR_twoBlock_eq_prod β v q r hSep a₀ b₀ e⟩

#print axioms specKR_twoBlock_eq_prod_probability

private def regionLeft (q r : Block d N)
    (A : RL d s N ({q, r} : Finset (Block d N)) → SU2) : BL d s N q → SU2 :=
  fun a => A ⟨a.1, Finset.mem_insert.mpr (Or.inl a.2)⟩

private def regionRight (q r : Block d N)
    (A : RL d s N ({q, r} : Finset (Block d N)) → SU2) : BL d s N r → SU2 :=
  fun b => A ⟨b.1, Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr b.2))⟩

private theorem regionLeft_twoBlockFill (q r : Block d N)
    (a : BL d s N q → SU2) (b : BL d s N r → SU2) :
    regionLeft q r (twoBlockFill q r a b) = a := by
  funext c
  simp only [regionLeft, twoBlockFill, dif_pos c.2]

private theorem regionRight_twoBlockFill (q r : Block d N) (hqr : q ≠ r)
    (a : BL d s N q → SU2) (b : BL d s N r → SU2) :
    regionRight q r (twoBlockFill q r a b) = b := by
  funext c
  have hc : blk c.1.1.1.1 ≠ q := fun h => hqr (h.symm.trans c.2)
  simp only [regionRight, twoBlockFill, dif_neg hc]

/-- Products of tests on the two separated blocks have factorized
conditional expectations under the actual regional specification. -/
theorem lintegral_specKR_twoBlock_mul (β : ℝ) (v : Block d N × Fin d → SU2)
    (q r : Block d N) (hSep : ¬ InCollar q r)
    (e : XL d s N ({q, r} : Finset (Block d N)) → SU2)
    (f : (BL d s N q → SU2) → ℝ≥0∞) (g : (BL d s N r → SU2) → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g) :
    let γ := specKR β v {q, r} e
    (∫⁻ A, f (regionLeft q r A) * g (regionRight q r A) ∂γ) =
      (∫⁻ A, f (regionLeft q r A) ∂γ) * (∫⁻ A, g (regionRight q r A) ∂γ) := by
  classical
  obtain ⟨μ, ν, hμ, hν, hProd⟩ := specKR_twoBlock_eq_prod_probability β v q r hSep e
  letI : IsProbabilityMeasure μ := hμ
  letI : IsProbabilityMeasure ν := hν
  let T := fun z : (BL d s N q → SU2) × (BL d s N r → SU2) => twoBlockFill q r z.1 z.2
  have hqr : q ≠ r := by
    intro hr
    subst r
    exact hSep fun i => Or.inl (sub_self _)
  have hT : Measurable T := (measurePreserving_twoBlockFill q r hqr).measurable
  have hL (z : (BL d s N q → SU2) × (BL d s N r → SU2)) : regionLeft q r (T z) = z.1 :=
    regionLeft_twoBlockFill q r z.1 z.2
  have hR (z : (BL d s N q → SU2) × (BL d s N r → SU2)) : regionRight q r (T z) = z.2 :=
    regionRight_twoBlockFill q r hqr z.1 z.2
  have hfL : Measurable (fun A => f (regionLeft q r A)) :=
    hf.comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _)
  have hgR : Measurable (fun A => g (regionRight q r A)) :=
    hg.comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _)
  dsimp only
  have hMul : Measurable (fun A => f (regionLeft q r A) * g (regionRight q r A)) :=
    hfL.mul hgR
  rw [hProd]
  rw [lintegral_map hMul hT, lintegral_map hfL hT, lintegral_map hgR hT]
  simp only [hL, hR, lintegral_prod_mul hf.aemeasurable hg.aemeasurable]
  have hLf : (∫⁻ z, f z.1 ∂μ.prod ν) = ∫⁻ x, f x ∂μ := by
    have h : Measurable (fun z : (BL d s N q → SU2) × (BL d s N r → SU2) => f z.1) :=
      hf.comp measurable_fst
    rw [lintegral_prod (fun z => f z.1) h.aemeasurable]
    simp
  have hRg : (∫⁻ z, g z.2 ∂μ.prod ν) = ∫⁻ y, g y ∂ν := by
    have h : Measurable (fun z : (BL d s N q → SU2) × (BL d s N r → SU2) => g z.2) :=
      hg.comp measurable_snd
    rw [lintegral_prod (fun z => g z.2) h.aemeasurable]
    simp
  rw [hLf, hRg]

private theorem mergeR_region (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (A : RL d s N R → SU2) (e : XL d s N R → SU2) (c : RL d s N R) :
    mergeR v R A e c.1.1.1 = A c := by
  classical
  rw [mergeR, setAx_of_not _ _ c.1.2, freeCfg_free _ ⟨c.1.1.2, c.1.2⟩]
  simp [eSplitR, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, c.2]

private theorem mergeR_eq_mergeV_of_agree (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N)) (A A₀ : RL d s N R → SU2) (e : XL d s N R → SU2)
    (q : Block d N) (hq : q ∈ R) (a : BL d s N q → SU2)
    (hInside : ∀ c : BL d s N q, A ⟨c.1, c.2.symm ▸ hq⟩ = a c)
    (hOutside : ∀ c : RL d s N R, blk c.1.1.1.1 ≠ q → A c = A₀ c) :
    mergeR v R A e = mergeV v q a (extOf q (mergeR v R A₀ e)) := by
  classical
  funext ℓ
  by_cases hf : IsFree ℓ
  · let l : FL d s N := ⟨⟨ℓ, hf.1⟩, hf.2⟩
    by_cases hb : blk ℓ.1 = q
    · let c : BL d s N q := ⟨l, hb⟩
      exact (mergeR_region v R A e ⟨l, hb.symm ▸ hq⟩).trans
        ((hInside c).trans (mergeV_block v q a _ c).symm)
    · let c : EL d s N q := ⟨l, hb⟩
      have h : mergeR v R A e ℓ = mergeR v R A₀ e ℓ :=
        mergeR_paired_congr v R A A₀ e ℓ fun x hx => hOutside x (by simpa only [hx] using hb)
      exact h.trans (mergeV_ext v q a (extOf q (mergeR v R A₀ e)) c).symm
  · by_cases ht : IsTree ℓ
    · rw [mergeR, setAx_of_tree _ _ ht, freeCfg_tree _ _ ht, mergeV_tree v q _ _ ht]
    · have hax : IsAx ℓ := by by_contra h; exact hf ⟨ht, h⟩
      obtain ⟨qμ, rfl⟩ := hax
      simp only [mergeR, mergeV, setAx_axLink]

/-- Freezing the right filling yields the exact one-block merge on the left. -/
theorem mergeR_twoBlockFill_eq_mergeV_left (v : Block d N × Fin d → SU2)
    (q r : Block d N) (a a₀ : BL d s N q → SU2) (b₀ : BL d s N r → SU2)
    (e : XL d s N ({q, r} : Finset (Block d N)) → SU2) :
    mergeR v {q, r} (twoBlockFill q r a b₀) e =
      mergeV v q a (extOf q (mergeR v {q, r} (twoBlockFill q r a₀ b₀) e)) := by
  classical
  refine mergeR_eq_mergeV_of_agree v _ _ _ e q (Finset.mem_insert_self _ _) a ?_ ?_
  · intro c
    simp only [twoBlockFill, dif_pos c.2]
  · intro c hc
    simp only [twoBlockFill, dif_neg hc]

/-- Freezing the left filling yields the exact one-block merge on the right. -/
theorem mergeR_twoBlockFill_eq_mergeV_right (v : Block d N × Fin d → SU2)
    (q r : Block d N) (hqr : q ≠ r)
    (a₀ : BL d s N q → SU2) (b b₀ : BL d s N r → SU2)
    (e : XL d s N ({q, r} : Finset (Block d N)) → SU2) :
    mergeR v {q, r} (twoBlockFill q r a₀ b) e =
      mergeV v r b (extOf r (mergeR v {q, r} (twoBlockFill q r a₀ b₀) e)) := by
  classical
  refine mergeR_eq_mergeV_of_agree v _ _ _ e r
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) b ?_ ?_
  · intro c
    have h : blk c.1.1.1.1 ≠ q := fun h => hqr (h.symm.trans c.2)
    simp only [twoBlockFill, dif_neg h]
  · intro c hc
    have hq := (Finset.mem_insert.mp c.2).resolve_right (fun h => hc (Finset.mem_singleton.mp h))
    simp only [twoBlockFill, dif_pos hq]

/-- Both factors of the separated regional specification are the native
one-block specification kernels at the same frozen regional configuration. -/
theorem specKR_twoBlock_eq_prod_specKV (β : ℝ) (v : Block d N × Fin d → SU2)
    (q r : Block d N) (hSep : ¬ InCollar q r)
    (a₀ : BL d s N q → SU2) (b₀ : BL d s N r → SU2)
    (e : XL d s N ({q, r} : Finset (Block d N)) → SU2) :
    let W₀ := mergeR v {q, r} (twoBlockFill q r a₀ b₀) e
    specKR β v {q, r} e =
      ((specKV β v q (extOf q W₀)).prod (specKV β v r (extOf r W₀))).map
        (fun z => twoBlockFill q r z.1 z.2) := by
  let W₀ := mergeR v {q, r} (twoBlockFill q r a₀ b₀) e
  let f := fun a : BL d s N q → SU2 => boltz β (mergeR v {q, r} (twoBlockFill q r a b₀) e)
  let g := fun b : BL d s N r → SU2 => boltz β (mergeR v {q, r} (twoBlockFill q r a₀ b) e)
  have hqr : q ≠ r := by
    intro h
    subst r
    exact hSep fun i => Or.inl (sub_self _)
  have hf : f = fun a => boltz β (mergeV v q a (extOf q W₀)) :=
    funext fun a => congrArg (boltz β) (mergeR_twoBlockFill_eq_mergeV_left v q r a a₀ b₀ e)
  have hg : g = fun b => boltz β (mergeV v r b (extOf r W₀)) :=
    funext fun b => congrArg (boltz β) (mergeR_twoBlockFill_eq_mergeV_right v q r hqr a₀ b b₀ e)
  calc
    specKR β v {q, r} e =
        ((normalizedDensity (prodHaar (BL d s N q)) f).prod
          (normalizedDensity (prodHaar (BL d s N r)) g)).map
          (fun z => twoBlockFill q r z.1 z.2) := specKR_twoBlock_eq_prod β v q r hSep a₀ b₀ e
    _ = _ := by rw [hf, hg]; rfl

/-- Bounded signed block tests have zero conditional covariance under the
exact separated two-block specification, for each fixed exterior. -/
theorem covariance_specKR_twoBlock_eq_zero (β : ℝ) (v : Block d N × Fin d → SU2)
    (q r : Block d N) (hSep : ¬ InCollar q r)
    (e : XL d s N ({q, r} : Finset (Block d N)) → SU2)
    (f : (BL d s N q → SU2) → ℝ) (g : (BL d s N r → SU2) → ℝ)
    (hf : Measurable f) (hg : Measurable g) (F G : ℝ)
    (hfB : ∀ a, |f a| ≤ F) (hgB : ∀ b, |g b| ≤ G) :
    covariance (fun A => f (regionLeft q r A)) (fun A => g (regionRight q r A))
      (specKR β v {q, r} e) = 0 := by
  classical
  obtain ⟨μ, ν, hμ, hν, hProd⟩ := specKR_twoBlock_eq_prod_probability β v q r hSep e
  letI : IsProbabilityMeasure μ := hμ
  letI : IsProbabilityMeasure ν := hν
  let T := fun z : (BL d s N q → SU2) × (BL d s N r → SU2) => twoBlockFill q r z.1 z.2
  have hqr : q ≠ r := by
    intro hr
    subst r
    exact hSep fun i => Or.inl (sub_self _)
  have hT : Measurable T := (measurePreserving_twoBlockFill q r hqr).measurable
  have hL (z : (BL d s N q → SU2) × (BL d s N r → SU2)) : regionLeft q r (T z) = z.1 :=
    regionLeft_twoBlockFill q r z.1 z.2
  have hR (z : (BL d s N q → SU2) × (BL d s N r → SU2)) : regionRight q r (T z) = z.2 :=
    regionRight_twoBlockFill q r hqr z.1 z.2
  have hfL : Measurable (fun A => f (regionLeft q r A)) :=
    hf.comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _)
  have hgR : Measurable (fun A => g (regionRight q r A)) :=
    hg.comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _)
  have hf2 : MemLp f 2 μ := MemLp.of_bound hf.aestronglyMeasurable F
    (Filter.Eventually.of_forall fun a => by simpa only [Real.norm_eq_abs] using hfB a)
  have hg2 : MemLp g 2 ν := MemLp.of_bound hg.aestronglyMeasurable G
    (Filter.Eventually.of_forall fun b => by simpa only [Real.norm_eq_abs] using hgB b)
  rw [hProd, covariance_map_fun hfL.aestronglyMeasurable hgR.aestronglyMeasurable hT.aemeasurable]
  simp only [hL, hR]
  exact covariance_fst_snd_prod hf2 hg2

/-- Each signed regional block mean is exactly an expectation under its
one-block Wilson kernel evaluated at a common frozen filling. -/
theorem integral_specKR_twoBlock_marginals (β : ℝ) (v : Block d N × Fin d → SU2)
    (q r : Block d N) (hSep : ¬ InCollar q r)
    (a₀ : BL d s N q → SU2) (b₀ : BL d s N r → SU2)
    (e : XL d s N ({q, r} : Finset (Block d N)) → SU2)
    (f : (BL d s N q → SU2) → ℝ) (g : (BL d s N r → SU2) → ℝ)
    (hf : Measurable f) (hg : Measurable g) :
    let W₀ := mergeR v {q, r} (twoBlockFill q r a₀ b₀) e
    (∫ A, f (regionLeft q r A) ∂specKR β v {q, r} e) =
      (∫ a, f a ∂specKV β v q (extOf q W₀)) ∧
    (∫ A, g (regionRight q r A) ∂specKR β v {q, r} e) =
      (∫ b, g b ∂specKV β v r (extOf r W₀)) := by
  let W₀ := mergeR v {q, r} (twoBlockFill q r a₀ b₀) e
  let μ := specKV β v q (extOf q W₀)
  let ν := specKV β v r (extOf r W₀)
  let T := fun z : (BL d s N q → SU2) × (BL d s N r → SU2) => twoBlockFill q r z.1 z.2
  have hqr : q ≠ r := by
    intro hr
    subst r
    exact hSep fun i => Or.inl (sub_self _)
  have hT : Measurable T := (measurePreserving_twoBlockFill q r hqr).measurable
  have hL (z : (BL d s N q → SU2) × (BL d s N r → SU2)) : regionLeft q r (T z) = z.1 :=
    regionLeft_twoBlockFill q r z.1 z.2
  have hR (z : (BL d s N q → SU2) × (BL d s N r → SU2)) : regionRight q r (T z) = z.2 :=
    regionRight_twoBlockFill q r hqr z.1 z.2
  have hfL : Measurable (fun A => f (regionLeft q r A)) :=
    hf.comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _)
  have hgR : Measurable (fun A => g (regionRight q r A)) :=
    hg.comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _)
  have hProd : specKR β v {q, r} e = (μ.prod ν).map T :=
    specKR_twoBlock_eq_prod_specKV β v q r hSep a₀ b₀ e
  change (∫ A, f (regionLeft q r A) ∂specKR β v {q, r} e) = (∫ a, f a ∂μ) ∧
    (∫ A, g (regionRight q r A) ∂specKR β v {q, r} e) = (∫ b, g b ∂ν)
  rw [hProd, integral_map hT.aemeasurable hfL.aestronglyMeasurable,
    integral_map hT.aemeasurable hgR.aestronglyMeasurable]
  simp only [hL, hR]
  constructor
  · rw [← integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable,
      (measurePreserving_fst (μ := μ) (ν := ν)).map_eq]
  · rw [← integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable,
      (measurePreserving_snd (μ := μ) (ν := ν)).map_eq]

#print axioms integral_specKR_twoBlock_marginals

/-- The covariance of two bounded block tests under the same Wilson law
is exactly the covariance of their means over the shared regional exterior. -/
theorem condLaw5_twoBlock_covariance_eq_regionalMeans (β : ℝ)
    (v : Block d N × Fin d → SU2) (q r : Block d N) (hSep : ¬ InCollar q r)
    (f : (BL d s N q → SU2) → ℝ) (g : (BL d s N r → SU2) → ℝ)
    (hf : Measurable f) (hg : Measurable g) (F G : ℝ)
    (hfB : ∀ a, |f a| ≤ F) (hgB : ∀ b, |g b| ≤ G) :
    covariance (fun W : Link d s N → SU2 => f (fun a => W a.1.1.1))
      (fun W => g (fun b => W b.1.1.1)) (condLaw5 β v) =
    covariance
      (fun W => ∫ A, f (regionLeft q r A) ∂specKR β v {q, r} (extR {q, r} W))
      (fun W => ∫ A, g (regionRight q r A) ∂specKR β v {q, r} (extR {q, r} W))
      (condLaw5 β v) := by
  let L := fun W : Link d s N → SU2 => f (fun a => W a.1.1.1)
  let H := fun W : Link d s N → SU2 => g (fun b => W b.1.1.1)
  have hL : Measurable L := hf.comp (measurable_pi_lambda _ fun a => measurable_pi_apply a.1.1.1)
  have hH : Measurable H := hg.comp (measurable_pi_lambda _ fun b => measurable_pi_apply b.1.1.1)
  have hleft (A : RL d s N ({q, r} : Finset (Block d N)) → SU2) (e : XL d s N {q, r} → SU2) :
      L (mergeR v {q, r} A e) = f (regionLeft q r A) := by
    unfold L
    congr 1
    exact funext fun a => mergeR_region v {q, r} A e ⟨a.1, Finset.mem_insert.mpr (Or.inl a.2)⟩
  have hright (A : RL d s N ({q, r} : Finset (Block d N)) → SU2) (e : XL d s N {q, r} → SU2) :
      H (mergeR v {q, r} A e) = g (regionRight q r A) := by
    unfold H
    congr 1
    exact funext fun b =>
      mergeR_region v {q, r} A e ⟨b.1, Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr b.2))⟩
  have hZero (e : XL d s N ({q, r} : Finset (Block d N)) → SU2) :
      covariance (fun A => L (mergeR v {q, r} A e)) (fun A => H (mergeR v {q, r} A e))
        (specKR β v {q, r} e) = 0 := by
    simp only [hleft, hright]
    exact covariance_specKR_twoBlock_eq_zero β v q r hSep e f g hf hg F G hfB hgB
  have h := BalabanStage15RealDLR.condLaw5_covariance_eq_regionalMeans_of_zero β v {q, r}
    L H hL hH F G (fun _ => hfB _) (fun _ => hgB _) hZero
  simpa only [hleft, hright] using h

/-- The separated-block covariance is a covariance under the exact
exterior marginal law of the two actual one-block expectations. -/
theorem condLaw5_twoBlock_covariance_eq_exterior (β : ℝ)
    (v : Block d N × Fin d → SU2) (q r : Block d N) (hSep : ¬ InCollar q r)
    (a₀ : BL d s N q → SU2) (b₀ : BL d s N r → SU2)
    (f : (BL d s N q → SU2) → ℝ) (g : (BL d s N r → SU2) → ℝ)
    (hf : Measurable f) (hg : Measurable g) (F G : ℝ)
    (hfB : ∀ a, |f a| ≤ F) (hgB : ∀ b, |g b| ≤ G) :
    let W₀ := fun e => mergeR v {q, r} (twoBlockFill q r a₀ b₀) e
    covariance (fun W : Link d s N → SU2 => f (fun a => W a.1.1.1))
      (fun W => g (fun b => W b.1.1.1)) (condLaw5 β v) =
    covariance (fun e => ∫ a, f a ∂specKV β v q (extOf q (W₀ e)))
      (fun e => ∫ b, g b ∂specKV β v r (extOf r (W₀ e)))
      ((condLaw5 β v).map (extR {q, r})) := by
  let W₀ := fun e => mergeR v {q, r} (twoBlockFill q r a₀ b₀) e
  let U := fun e => ∫ a, f a ∂specKV β v q (extOf q (W₀ e))
  let V := fun e => ∫ b, g b ∂specKV β v r (extOf r (W₀ e))
  have hU (e : XL d s N ({q, r} : Finset (Block d N)) → SU2) :
      (∫ A, f (regionLeft q r A) ∂specKR β v {q, r} e) = U e :=
    (integral_specKR_twoBlock_marginals β v q r hSep a₀ b₀ e f g hf hg).1
  have hV (e : XL d s N ({q, r} : Finset (Block d N)) → SU2) :
      (∫ A, g (regionRight q r A) ∂specKR β v {q, r} e) = V e :=
    (integral_specKR_twoBlock_marginals β v q r hSep a₀ b₀ e f g hf hg).2
  have hUm : Measurable U := by
    rw [← funext hU]
    have h := BalabanStage15RealDLR.measurable_integral_specKR β v {q, r}
      (fun W : Link d s N → SU2 => f (fun a => W a.1.1.1))
      (hf.comp (measurable_pi_lambda _ fun a => measurable_pi_apply a.1.1.1))
      F (fun _ => hfB _)
    convert h using 1
    funext e
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun A => (congrArg f (funext fun a =>
      mergeR_region v {q, r} A e ⟨a.1, Finset.mem_insert.mpr (Or.inl a.2)⟩)).symm
  have hVm : Measurable V := by
    rw [← funext hV]
    have h := BalabanStage15RealDLR.measurable_integral_specKR β v {q, r}
      (fun W : Link d s N → SU2 => g (fun b => W b.1.1.1))
      (hg.comp (measurable_pi_lambda _ fun b => measurable_pi_apply b.1.1.1))
      G (fun _ => hgB _)
    convert h using 1
    funext e
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun A => (congrArg g (funext fun b =>
      mergeR_region v {q, r} A e
        ⟨b.1, Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr b.2))⟩)).symm
  change _ = covariance U V ((condLaw5 β v).map (extR {q, r}))
  rw [condLaw5_twoBlock_covariance_eq_regionalMeans β v q r hSep f g hf hg F G hfB hgB,
    covariance_map_fun hUm.aestronglyMeasurable hVm.aestronglyMeasurable
      (measurable_extR {q, r}).aemeasurable]
  simp only [hU, hV]

/-- Refilling the region does not change the one-block specification when
the region contains no other block in the block's collar. -/
theorem specKV_extOf_mergeR_eq (β : ℝ) (v : Block d N × Fin d → SU2)
    (q : Block d N) (R : Finset (Block d N))
    (hR : ∀ b ∈ R, InCollar q b → b = q)
    (A : RL d s N R → SU2) (W : Link d s N → SU2) :
    specKV β v q (extOf q (mergeR v R A (extR R W))) = specKV β v q (extOf q W) := by
  refine specKV_local β q v v _ _ (fun _ _ => rfl) fun c hc => ?_
  have hout : blk c.1.1.1.1 ∉ R :=
    fun hm => c.2 (hR _ hm hc.inCollar)
  exact congrFun (extR_mergeR v R A (extR R W)) ⟨c.1, hout⟩

/-- Separated block covariance under the same exact Wilson law is the
covariance of the actual one-block conditional means on that law. -/
theorem condLaw5_twoBlock_covariance_eq_specKV (β : ℝ)
    (v : Block d N × Fin d → SU2) (q r : Block d N) (hSep : ¬ InCollar q r)
    (f : (BL d s N q → SU2) → ℝ) (g : (BL d s N r → SU2) → ℝ)
    (hf : Measurable f) (hg : Measurable g) (F G : ℝ)
    (hfB : ∀ a, |f a| ≤ F) (hgB : ∀ b, |g b| ≤ G) :
    covariance (fun W : Link d s N → SU2 => f (fun a => W a.1.1.1))
      (fun W => g (fun b => W b.1.1.1)) (condLaw5 β v) =
    covariance (fun W => ∫ a, f a ∂specKV β v q (extOf q W))
      (fun W => ∫ b, g b ∂specKV β v r (extOf r W)) (condLaw5 β v) := by
  have hSep' : ¬ InCollar r q := by
    intro h
    apply hSep
    intro i
    have heq := neg_sub (q i) (r i)
    rcases h i with hi | hi | hi
    · exact Or.inl (by rw [← heq, hi, neg_zero])
    · exact Or.inr (Or.inr (by rw [← heq, hi]))
    · exact Or.inr (Or.inl (by rw [← heq, hi, neg_neg]))
  have hL (b : Block d N) (hb : b ∈ ({q, r} : Finset (Block d N))) (hc : InCollar q b) :
      b = q := by
    rcases Finset.mem_insert.mp hb with h | h
    · exact h
    · exact False.elim (hSep (Finset.mem_singleton.mp h ▸ hc))
  have hR (b : Block d N) (hb : b ∈ ({q, r} : Finset (Block d N))) (hc : InCollar r b) :
      b = r := by
    rcases Finset.mem_insert.mp hb with h | h
    · exact False.elim (hSep' (h ▸ hc))
    · exact Finset.mem_singleton.mp h
  let A := twoBlockFill q r (fun _ : BL d s N q => (1 : SU2)) (fun _ : BL d s N r => 1)
  have hMeans (W : Link d s N → SU2) :=
    integral_specKR_twoBlock_marginals β v q r hSep (fun _ => 1) (fun _ => 1)
      (extR {q, r} W) f g hf hg
  have hl (W : Link d s N → SU2) :
      (∫ B, f (regionLeft q r B) ∂specKR β v {q, r} (extR {q, r} W)) =
      (∫ a, f a ∂specKV β v q (extOf q W)) :=
    (hMeans W).1.trans (congrArg (fun μ => ∫ a, f a ∂μ) (specKV_extOf_mergeR_eq β v q _ hL A W))
  have hr (W : Link d s N → SU2) :
      (∫ B, g (regionRight q r B) ∂specKR β v {q, r} (extR {q, r} W)) =
      (∫ b, g b ∂specKV β v r (extOf r W)) :=
    (hMeans W).2.trans (congrArg (fun μ => ∫ b, g b ∂μ) (specKV_extOf_mergeR_eq β v r _ hR A W))
  rw [condLaw5_twoBlock_covariance_eq_regionalMeans β v q r hSep f g hf hg F G hfB hgB]
  simp only [hl, hr]

/-- Agreement on the exterior free links of plaquettes touching a block
determines its conditional expectation, for any bounded test of the block. -/
def IsTouchingExteriorTest (q : Block d N) (H : (Link d s N → SU2) → ℝ) : Prop :=
  ∀ W W', (∀ c : EL d s N q, TouchLink q c.1.1.1 → W c.1.1.1 = W' c.1.1.1) → H W = H W'

private theorem specKV_mean_properties (β : ℝ) (v : Block d N × Fin d → SU2)
    (q : Block d N)
    (f : (BL d s N q → SU2) → ℝ) (hf : Measurable f) (F : ℝ) (hfB : ∀ a, |f a| ≤ F) :
    let U := fun W : Link d s N → SU2 => ∫ a, f a ∂specKV β v q (extOf q W)
    Measurable U ∧ (∀ W, |U W| ≤ F) ∧ IsTouchingExteriorTest q U := by
  let U := fun W : Link d s N → SU2 => ∫ a, f a ∂specKV β v q (extOf q W)
  refine ⟨?_, ?_, ?_⟩
  · exact (BalabanStage15RealDLR.measurable_integral_specKV β v q f hf).comp (measurable_extOf q)
  · intro W
    simpa [U, Real.norm_eq_abs, Measure.real] using
      norm_integral_le_of_norm_le_const (μ := specKV β v q (extOf q W)) (f := f) (C := F)
        (Filter.Eventually.of_forall fun a => by simpa only [Real.norm_eq_abs] using hfB a)
  · intro W W' h
    change (∫ a, f a ∂specKV β v q (extOf q W)) = ∫ a, f a ∂specKV β v q (extOf q W')
    rw [specKV_local β q v v (extOf q W) (extOf q W') (fun _ _ => rfl) (fun c hc => h c hc)]

/-- A bound on the covariance of touching exterior tests under the exact
Wilson law transfers to bounded separated-block tests with the same constant. -/
theorem abs_condLaw5_twoBlock_covariance_le_of_exterior (β : ℝ)
    (v : Block d N × Fin d → SU2) (q r : Block d N) (hSep : ¬ InCollar q r)
    (rate : ℝ) (hMix : ∀ U V : (Link d s N → SU2) → ℝ,
      Measurable U → Measurable V → IsTouchingExteriorTest q U → IsTouchingExteriorTest r V →
      ∀ F G : ℝ, (∀ W, |U W| ≤ F) → (∀ W, |V W| ≤ G) →
        |covariance U V (condLaw5 β v)| ≤ rate * F * G)
    (f : (BL d s N q → SU2) → ℝ) (g : (BL d s N r → SU2) → ℝ)
    (hf : Measurable f) (hg : Measurable g) (F G : ℝ)
    (hfB : ∀ a, |f a| ≤ F) (hgB : ∀ b, |g b| ≤ G) :
    |covariance (fun W : Link d s N → SU2 => f (fun a => W a.1.1.1))
      (fun W => g (fun b => W b.1.1.1)) (condLaw5 β v)| ≤ rate * F * G := by
  obtain ⟨hUm, hUb, hUl⟩ := specKV_mean_properties β v q f hf F hfB
  obtain ⟨hVm, hVb, hVl⟩ := specKV_mean_properties β v r g hg G hgB
  rw [condLaw5_twoBlock_covariance_eq_specKV β v q r hSep f g hf hg F G hfB hgB]
  exact hMix _ _ hUm hVm hUl hVl F G hUb hVb

#print axioms abs_condLaw5_twoBlock_covariance_le_of_exterior

#print axioms specKV_extOf_mergeR_eq
#print axioms condLaw5_twoBlock_covariance_eq_specKV

#print axioms condLaw5_twoBlock_covariance_eq_exterior

#print axioms condLaw5_twoBlock_covariance_eq_regionalMeans

#print axioms covariance_specKR_twoBlock_eq_zero

#print axioms specKR_twoBlock_eq_prod_specKV

#print axioms lintegral_specKR_twoBlock_mul

#print axioms specKR_twoBlock_eq_prod

#print axioms measurePreserving_twoBlockFill

#print axioms wilsonDev_twoBlockFill_rectangle
#print axioms boltz_twoBlockFill_rectangle

end MathIR.YM.BalabanStage15SeparatedBlocks
