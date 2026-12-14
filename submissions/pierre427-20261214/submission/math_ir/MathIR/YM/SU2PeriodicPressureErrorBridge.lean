/-
  MathIR/YM/SU2PeriodicPressureErrorBridge.lean

  Per-Time Ursell Coefficient Equality Across Periods `R, R' ≥ n + 2` and
  Explicit Strong-Coupling Periodic-to-Infinite-Time Pressure Error Bound
  (`leanprover/lean4:v4.32.0`, targeted Mathlib imports only, zero `sorry`,
  zero `admit`, zero `axiom`, zero `native_decide`, zero warnings, standard
  axioms `[propext, Classical.choice, Quot.sound]`).

  Composes:
  - `SU2PeriodicUrsellFamilyLiftBridge` (`rootedSmallUrsellEquiv`, `liftUrsellMember_incompat_iff`,
    `liftUrsellFamily_prod_activity_eq`),
  - `ComplexKPLogUniquenessAndUrsellBridge` (`canonicalLogCoeff`, `taylorCoeff_eq_canonicalLogCoeff`,
    `canonicalLogCoeff_complexPolymerZ_eq_ursell_sum`),
  - `SU2PeriodicKPInstantiationBridge` (`per_complex_kp_condition`, `sum_perComplexKPWeight_le_volume`,
    `spatialTorus3D_allPerPlaqs_card`, `perKPBeta0`),
  - `SU2PeriodicKPWideWindowBridge` (`per_complex_kp_condition_wide`,
    `sum_perComplexKPWeight_le_volume_wide`, `perKPBeta1`),
  - `SU2PeriodicAllLinksHaarBridge` (`wilsonZ_perLink_eq_full4DPeriodicWilsonPartition`,
    `full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral`),
  - `SU2FixedSlicePressureAndExcitedTraceBridge` (`fixed_slice_pressure_tendsto_log_r0`).

  Proves:
  1. Periodic temporal-shift invariance of `perPolymerWeight`, `PerLinkConnected`, and
     `perFamilyIncompat` under `Fin R` translations `t ↦ t + τ`.
  2. First-polymer rooting (`1 / |Γ₀|`) and exact per-time Taylor coefficient equality across
     periods `R, R' ≥ n + 2`:
       `(1 / R) * canonicalLogCoeff (perComplexPolymerZ S R β Finset.univ) n`
       `= (1 / R') * canonicalLogCoeff (perComplexPolymerZ S R' β Finset.univ) n`.
  3. Common-cutoff (`N = R - 2`) normalized Cauchy tail comparison for `3 ≤ R ≤ R'` (with exact
     cancellation of `6 L³ log c₀`), and `R' → ∞` passage via `fixed_slice_pressure_tendsto_log_r0`
     giving the unconditional strong-coupling pressure error bound (no separate infinite-cylinder
     `log Z` construction needed):
       `|Real.log (seamGaugeProjectedCyclicKernelIntegral (spatialTorus3D L) β R) / R - Real.log E.r0|`
       `  ≤ ((9 / 100) * (L : ℝ) ^ 3) / (r ^ (R - 2) * (r - 1))`
     for every `L ≥ 1`, `R ≥ 3`, `r > 1`, `0 ≤ β ≤ perKPBeta0 r`.
     The wider window `0 ≤ β ≤ perKPBeta1 r = 9 / (16000 * r * exp 2)` uses the
     same pressure comparison with coefficient `81 / 200`.

  Explicit scope boundary:
  - Both bounds hold at strong coupling, at fixed spatial size `L ≥ 1` and temporal period `R ≥ 3` (the `L³` prefactor is explicit).
    The diagonal `R = L → ∞` consequence in the original window
    (`Z_L / r0^L → 1`) is stated in `SU2StrongCouplingMarkedFirstDifferenceAssembly`
    (`strongCoupling_excZ_le`, `strongCoupling_excZ_diag_tendsto_zero`).  Intermediate/weak
    coupling and the continuum limit `a → 0` remain open.
-/
import MathIR.YM.ComplexKPLogUniquenessAndUrsellBridge
import MathIR.YM.SU2PeriodicKPWideWindowBridge
import MathIR.YM.SU2PeriodicAllLinksHaarBridge
import MathIR.YM.SU2FixedSlicePressureAndExcitedTraceBridge

noncomputable section

namespace MathIR.YM.SU2PeriodicPressureError

open scoped BigOperators
open Metric Filter Topology MeasureTheory
open MathIR.YM.KoteckyPreissPolymerConvergence
open MathIR.YM.SU2WeylCharacter
open MathIR.YM.SU2ProductHaarWilsonAreaLaw
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2MultiPlaquetteHaarPolymer
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PeriodicCylinderClusterLift
open MathIR.YM.SU2PeriodicReverseClusterLift
open MathIR.YM.SU2PeriodicUrsellFamilyLift
open MathIR.YM.SU2PeriodicPolymerPartition
open MathIR.YM.ComplexKPCauchyTail
open MathIR.YM.ComplexKPLogUniquenessAndUrsell
open MathIR.YM.SU2PeriodicKPInstantiation
open MathIR.YM.SU2PeriodicKPWideWindow
open MathIR.YM.SU2PeriodicAllLinksHaarBridge
open MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward
open MathIR.YM.SU2PeriodicTemporalWindingClusterTrace
open MathIR.YM.SU2FixedSlicePressureAndExcitedTrace

-- ============================================================================
-- Section 1: Periodic Time-Shift Automorphism on `T_R` & Weight Invariance
-- ============================================================================

/-- Temporal translation by `τ : Fin R` on periodic links `PerLink S R`. -/
def shiftPerLink {S : SpatialSlice} {R : ℕ} [NeZero R] (τ : Fin R) :
    PerLink S R ≃ PerLink S R where
  toFun
    | .spatial t e => .spatial (t + τ) e
    | .temporal t v => .temporal (t + τ) v
  invFun
    | .spatial t e => .spatial (t - τ) e
    | .temporal t v => .temporal (t - τ) v
  left_inv x := by cases x <;> simp [add_sub_cancel_right]
  right_inv x := by cases x <;> simp [sub_add_cancel]

/-- Temporal translation by `τ : Fin R` on periodic plaquettes `PerPlaq S R`. -/
def shiftPerPlaq {S : SpatialSlice} {R : ℕ} [NeZero R] (τ : Fin R) :
    PerPlaq S R ≃ PerPlaq S R where
  toFun
    | .spatial t q => .spatial (t + τ) q
    | .temporal t e => .temporal (t + τ) e
  invFun
    | .spatial t q => .spatial (t - τ) q
    | .temporal t e => .temporal (t - τ) e
  left_inv x := by cases x <;> simp [add_sub_cancel_right]
  right_inv x := by cases x <;> simp [sub_add_cancel]

lemma perPlaqLinks_shiftPerPlaq {S : SpatialSlice} {R : ℕ} [NeZero R]
    (τ : Fin R) (p : PerPlaq S R) :
    perPlaqLinks S R (shiftPerPlaq τ p) = (perPlaqLinks S R p).image (shiftPerLink τ) := by
  cases p with
  | spatial t q =>
    simp [shiftPerPlaq, shiftPerLink, perPlaqLinks]
  | temporal t e =>
    dsimp [shiftPerPlaq, shiftPerLink, perPlaqLinks]
    simp only [Finset.image_insert, Finset.image_singleton, add_right_comm]

lemma perSupportLinks_image_shiftPerPlaq {S : SpatialSlice} {R : ℕ} [NeZero R]
    (τ : Fin R) (Γ : Finset (PerPlaq S R)) :
    perSupportLinks S R (Γ.image (shiftPerPlaq τ)) =
      (perSupportLinks S R Γ).image (shiftPerLink τ) := by
  ext ℓ
  simp only [perSupportLinks, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨q, ⟨p, hp, rfl⟩, hℓ⟩
    rw [perPlaqLinks_shiftPerPlaq, Finset.mem_image] at hℓ
    rcases hℓ with ⟨ℓ₀, hℓ₀, rfl⟩
    exact ⟨ℓ₀, ⟨p, hp, hℓ₀⟩, rfl⟩
  · rintro ⟨ℓ₀, ⟨p, hp, hℓ₀⟩, rfl⟩
    refine ⟨shiftPerPlaq τ p, ⟨p, hp, rfl⟩, ?_⟩
    rw [perPlaqLinks_shiftPerPlaq]
    exact Finset.mem_image.mpr ⟨ℓ₀, hℓ₀, rfl⟩

lemma perLinkConnected_image_shiftPerPlaq {S : SpatialSlice} {R : ℕ} [NeZero R]
    (τ : Fin R) {Γ : Finset (PerPlaq S R)} (hconn : PerLinkConnected S R Γ) :
    PerLinkConnected S R (Γ.image (shiftPerPlaq τ)) := by
  intro A hAsub hAne hBne
  let A₀ : Finset (PerPlaq S R) := A.image (shiftPerPlaq τ).symm
  have hA₀_sub : A₀ ⊆ Γ := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, hqA, rfl⟩
    rcases Finset.mem_image.mp (hAsub hqA) with ⟨p', hp'Γ, rfl⟩
    simpa using hp'Γ
  have hA₀_ne : A₀.Nonempty := hAne.image _
  have hB₀_ne : (Γ \ A₀).Nonempty := by
    rcases hBne with ⟨q, hq⟩
    rcases Finset.mem_sdiff.mp hq with ⟨hqim, hqNotA⟩
    rcases Finset.mem_image.mp hqim with ⟨p, hpΓ, rfl⟩
    refine ⟨p, Finset.mem_sdiff.mpr ⟨hpΓ, fun hpA₀ => hqNotA ?_⟩⟩
    rcases Finset.mem_image.mp hpA₀ with ⟨q', hq'A, hq'eq⟩
    have : shiftPerPlaq τ p = q' := by rw [← hq'eq, Equiv.apply_symm_apply]
    rwa [this]
  have hshare := hconn A₀ hA₀_sub hA₀_ne hB₀_ne
  rw [Finset.not_disjoint_iff] at hshare ⊢
  rcases hshare with ⟨ℓ, hℓA, hℓB⟩
  have hA_eq : A = A₀.image (shiftPerPlaq τ) := by
    ext q
    simp only [A₀, Finset.mem_image]
    constructor
    · intro hqA; exact ⟨(shiftPerPlaq τ).symm q, ⟨q, hqA, rfl⟩, Equiv.apply_symm_apply _ _⟩
    · rintro ⟨_, ⟨q', hq'A, rfl⟩, rfl⟩; simpa using hq'A
  have hB_eq : Γ.image (shiftPerPlaq τ) \ A = (Γ \ A₀).image (shiftPerPlaq τ) := by
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨⟨p, hpΓ, rfl⟩, hqNotA⟩
      refine ⟨p, ⟨hpΓ, fun hpA₀ => hqNotA ?_⟩, rfl⟩
      rw [hA_eq]; exact Finset.mem_image.mpr ⟨p, hpA₀, rfl⟩
    · rintro ⟨p, ⟨hpΓ, hpNotA₀⟩, rfl⟩
      refine ⟨⟨p, hpΓ, rfl⟩, fun hqA => hpNotA₀ ?_⟩
      exact Finset.mem_image.mpr ⟨shiftPerPlaq τ p, hqA, Equiv.symm_apply_apply _ _⟩
  rw [hB_eq, hA_eq, perSupportLinks_image_shiftPerPlaq, perSupportLinks_image_shiftPerPlaq]
  exact ⟨shiftPerLink τ ℓ, Finset.mem_image.mpr ⟨ℓ, hℓA, rfl⟩, Finset.mem_image.mpr ⟨ℓ, hℓB, rfl⟩⟩

/-- **Exact Time-Shift Invariance of `perPolymerWeight`:**
Shifting every plaquette in `Γ` by `τ : Fin R` leaves `perPolymerWeight S R β Γ` identically unchanged. -/
theorem perPolymerWeight_image_shiftPerPlaq (S : SpatialSlice) (R : ℕ) [NeZero R]
    (hp0 : Function.Injective S.p0) (β : ℝ) (τ : Fin R) (Γ : Finset (PerPlaq S R)) :
    perPolymerWeight S R β (Γ.image (shiftPerPlaq τ)) = perPolymerWeight S R β Γ := by
  classical
  unfold perPolymerWeight
  have hinj_plaq : Function.Injective (perPlaqToPlaq S R) := perPlaqToPlaq_injective S R hp0
  let Γ₁ := Γ.image (perPlaqToPlaq S R)
  let Γ₂ := (Γ.image (shiftPerPlaq τ)).image (perPlaqToPlaq S R)
  -- Explicit bijection `eΓ : Γ₁ ≃ Γ₂` induced by `shiftPerPlaq τ`
  have hmem_img : ∀ p : PerPlaq S R, p ∈ Γ →
      perPlaqToPlaq S R (shiftPerPlaq τ p) ∈ Γ₂ := fun p hp =>
    Finset.mem_image.mpr ⟨shiftPerPlaq τ p, Finset.mem_image.mpr ⟨p, hp, rfl⟩, rfl⟩
  have hmem_inv : ∀ p : PerPlaq S R, shiftPerPlaq τ p ∈ Γ.image (shiftPerPlaq τ) → p ∈ Γ := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, hqp⟩
    exact (shiftPerPlaq τ).injective hqp ▸ hq
  -- Measure-preserving reindexing `U ↦ U ∘ shiftPerLink τ` on `prodHaar (PerLink S R) su2HaarOnSU2`
  let me : (PerLink S R → SU2) ≃ᵐ (PerLink S R → SU2) :=
    MeasurableEquiv.piCongrLeft (fun _ => SU2) (shiftPerLink τ).symm
  have hmp : MeasurePreserving me (prodHaar (PerLink S R) su2HaarOnSU2)
      (prodHaar (PerLink S R) su2HaarOnSU2) :=
    measurePreserving_piCongrLeft (fun _ => su2HaarOnSU2) (shiftPerLink τ).symm
  have hme_apply : ∀ (U : PerLink S R → SU2) (ℓ : PerLink S R),
      me U ℓ = U (shiftPerLink τ ℓ) := fun U ℓ => by
    change Equiv.piCongrLeft (fun _ => SU2) (shiftPerLink τ).symm U ℓ = U (shiftPerLink τ ℓ)
    have h1 := Equiv.piCongrLeft_apply_apply (fun _ => SU2) (shiftPerLink τ).symm U (shiftPerLink τ ℓ)
    simpa [Equiv.symm_apply_apply] using h1
  have hhol_eq : ∀ (U : PerLink S R → SU2) (p : PerPlaq S R),
      SU2WilsonMeasureAndGauge.plaqHolonomy U (perPlaqToPlaq S R (shiftPerPlaq τ p)) =
      SU2WilsonMeasureAndGauge.plaqHolonomy (me U) (perPlaqToPlaq S R p) := by
    intro U p
    cases p with
    | spatial t q =>
      simp [SU2WilsonMeasureAndGauge.plaqHolonomy, OrientedLink.eval, perPlaqToPlaq,
        shiftPerPlaq, shiftPerLink, hme_apply]
    | temporal t e =>
      simp [SU2WilsonMeasureAndGauge.plaqHolonomy, OrientedLink.eval, perPlaqToPlaq,
        shiftPerPlaq, shiftPerLink, hme_apply, add_right_comm]
  -- Bijection between `Γ₁` and `Γ₂` via `p ∈ Γ ↦ perPlaqToPlaq S R (shiftPerPlaq τ p)`
  have hex_pre₁ : ∀ q : Γ₁, ∃ p ∈ Γ, perPlaqToPlaq S R p = q.1 := fun q =>
    Finset.mem_image.mp q.2
  have hex_pre₂ : ∀ q : Γ₂, ∃ p ∈ Γ, perPlaqToPlaq S R (shiftPerPlaq τ p) = q.1 := fun q => by
    rcases Finset.mem_image.mp q.2 with ⟨p', hp', hpeq⟩
    rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
    exact ⟨p, hp, hpeq⟩
  let eΓ : Γ₁ ≃ Γ₂ :=
    { toFun := fun q =>
        ⟨perPlaqToPlaq S R (shiftPerPlaq τ (Classical.choose (hex_pre₁ q))),
          hmem_img _ (Classical.choose_spec (hex_pre₁ q)).1⟩
      invFun := fun q =>
        ⟨perPlaqToPlaq S R (Classical.choose (hex_pre₂ q)),
          Finset.mem_image.mpr ⟨_, (Classical.choose_spec (hex_pre₂ q)).1, rfl⟩⟩
      left_inv := fun q => by
        apply Subtype.ext
        dsimp only
        have h1 := (Classical.choose_spec (hex_pre₁ q)).2
        have h2 := (Classical.choose_spec (hex_pre₂ ⟨perPlaqToPlaq S R
          (shiftPerPlaq τ (Classical.choose (hex_pre₁ q))),
          hmem_img _ (Classical.choose_spec (hex_pre₁ q)).1⟩)).2
        have h3 := (shiftPerPlaq τ).injective (hinj_plaq h2)
        rw [h3, h1]
      right_inv := fun q => by
        apply Subtype.ext
        dsimp only
        have h1 := (Classical.choose_spec (hex_pre₂ q)).2
        have h2 := (Classical.choose_spec (hex_pre₁ ⟨perPlaqToPlaq S R
          (Classical.choose (hex_pre₂ q)),
          Finset.mem_image.mpr ⟨_, (Classical.choose_spec (hex_pre₂ q)).1, rfl⟩⟩)).2
        have h3 := hinj_plaq h2
        rw [h3, h1] }
  have heΓ_hol : ∀ (U : PerLink S R → SU2) (q : Γ₁),
      SU2WilsonMeasureAndGauge.plaqHolonomy U (eΓ q).1 =
      SU2WilsonMeasureAndGauge.plaqHolonomy (me U) q.1 := fun U q => by
    have h1 := (Classical.choose_spec (hex_pre₁ q)).2
    change SU2WilsonMeasureAndGauge.plaqHolonomy U
        (perPlaqToPlaq S R (shiftPerPlaq τ (Classical.choose (hex_pre₁ q)))) =
      SU2WilsonMeasureAndGauge.plaqHolonomy (me U) q.1
    rw [hhol_eq U (Classical.choose (hex_pre₁ q)), h1]
  -- Reindex the `tsum` in `nonAbelianPolymerWeight` along `k ↦ k ∘ eΓ.symm`
  unfold nonAbelianPolymerWeight
  let eK : (Γ₁ → ℕ) ≃ (Γ₂ → ℕ) := Equiv.arrowCongr eΓ (Equiv.refl ℕ)
  rw [← eK.tsum_eq]
  refine tsum_congr fun k => ?_
  unfold nonAbelianPolymerTerm
  let fΓ : Plaq (perSrc S R) (perDst S R) → Plaq (perSrc S R) (perDst S R) :=
    fun q => if hq : q ∈ Γ₁ then (eΓ ⟨q, hq⟩).1 else q
  congr 1
  · -- Product of character ratios
    symm
    refine Finset.prod_nbij fΓ ?_ ?_ ?_ ?_
    · intro q hq; dsimp only [fΓ]; rw [dif_pos hq]; exact (eΓ ⟨q, hq⟩).2
    · intro q₁ h₁ q₂ h₂ h
      have h₁' : q₁ ∈ Γ₁ := Finset.mem_coe.mp h₁
      have h₂' : q₂ ∈ Γ₁ := Finset.mem_coe.mp h₂
      dsimp only [fΓ] at h
      rw [dif_pos h₁', dif_pos h₂'] at h
      have h' : eΓ ⟨q₁, h₁'⟩ = eΓ ⟨q₂, h₂'⟩ := Subtype.ext h
      exact congrArg Subtype.val (eΓ.injective h')
    · intro q hq
      have hq' : q ∈ Γ₂ := Finset.mem_coe.mp hq
      refine ⟨(eΓ.symm ⟨q, hq'⟩).1, Finset.mem_coe.mpr (eΓ.symm ⟨q, hq'⟩).2, ?_⟩
      dsimp only [fΓ]
      rw [dif_pos (eΓ.symm ⟨q, hq'⟩).2]
      change (eΓ (eΓ.symm ⟨q, hq'⟩)).1 = q
      rw [eΓ.apply_symm_apply]
    · intro q hq
      have hq' : q ∈ Γ₁ := hq
      have h1 : (eΓ ⟨q, hq'⟩).1 ∈ Γ₂ := (eΓ ⟨q, hq'⟩).2
      have hsym : eΓ.symm ⟨(eΓ ⟨q, hq'⟩).1, h1⟩ = ⟨q, hq'⟩ := eΓ.symm_apply_apply ⟨q, hq'⟩
      have hval : (if h : fΓ q ∈ Γ₂ then eK k ⟨fΓ q, h⟩ + 1 else 0) = k ⟨q, hq'⟩ + 1 := by
        simp only [fΓ, dif_pos hq', dif_pos h1, eK, Equiv.arrowCongr_apply, Function.comp_apply,
          Equiv.refl_apply, hsym]
      have hval1 : (if h : q ∈ Γ₁ then k ⟨q, h⟩ + 1 else 0) = k ⟨q, hq'⟩ + 1 := dif_pos hq'
      change (↑(if h : q ∈ Γ₁ then k ⟨q, h⟩ + 1 else 0) + 1) *
          wilsonCharRatio β (if h : q ∈ Γ₁ then k ⟨q, h⟩ + 1 else 0) =
        (↑(if h : fΓ q ∈ Γ₂ then eK k ⟨fΓ q, h⟩ + 1 else 0) + 1) *
          wilsonCharRatio β (if h : fΓ q ∈ Γ₂ then eK k ⟨fΓ q, h⟩ + 1 else 0)
      rw [hval1, hval]
  · -- Haar integral equality via `hmp`
    have hint : ∀ U : PerLink S R → SU2,
        (∏ q ∈ Γ₂, su2CharOnSU2 (if hq : q ∈ Γ₂ then eK k ⟨q, hq⟩ + 1 else 0)
          (SU2WilsonMeasureAndGauge.plaqHolonomy U q)) =
        (∏ q ∈ Γ₁, su2CharOnSU2 (if hq : q ∈ Γ₁ then k ⟨q, hq⟩ + 1 else 0)
          (SU2WilsonMeasureAndGauge.plaqHolonomy (me U) q)) := by
      intro U
      symm
      refine Finset.prod_nbij fΓ ?_ ?_ ?_ ?_
      · intro q hq; dsimp only [fΓ]; rw [dif_pos hq]; exact (eΓ ⟨q, hq⟩).2
      · intro q₁ h₁ q₂ h₂ h
        have h₁' : q₁ ∈ Γ₁ := Finset.mem_coe.mp h₁
        have h₂' : q₂ ∈ Γ₁ := Finset.mem_coe.mp h₂
        dsimp only [fΓ] at h
        rw [dif_pos h₁', dif_pos h₂'] at h
        have h' : eΓ ⟨q₁, h₁'⟩ = eΓ ⟨q₂, h₂'⟩ := Subtype.ext h
        exact congrArg Subtype.val (eΓ.injective h')
      · intro q hq
        have hq' : q ∈ Γ₂ := Finset.mem_coe.mp hq
        refine ⟨(eΓ.symm ⟨q, hq'⟩).1, Finset.mem_coe.mpr (eΓ.symm ⟨q, hq'⟩).2, ?_⟩
        dsimp only [fΓ]
        rw [dif_pos (eΓ.symm ⟨q, hq'⟩).2]
        change (eΓ (eΓ.symm ⟨q, hq'⟩)).1 = q
        rw [eΓ.apply_symm_apply]
      · intro q hq
        have h1 : (eΓ ⟨q, hq⟩).1 ∈ Γ₂ := (eΓ ⟨q, hq⟩).2
        dsimp only [fΓ]
        rw [dif_pos hq]
        simp only [eK, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply,
          dif_pos hq, dif_pos h1]
        have hsym : eΓ.symm ⟨(eΓ ⟨q, hq⟩).1, h1⟩ = ⟨q, hq⟩ := eΓ.symm_apply_apply ⟨q, hq⟩
        rw [hsym, heΓ_hol U ⟨q, hq⟩]
    exact (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hint)).trans
      (hmp.integral_comp' (fun U =>
        ∏ q ∈ Γ₁, su2CharOnSU2 (if hq : q ∈ Γ₁ then k ⟨q, hq⟩ + 1 else 0)
          (SU2WilsonMeasureAndGauge.plaqHolonomy U q)))

-- ============================================================================
-- Section 2: First-Polymer Rooting (`1 / |Γ₀|`) & Per-Time Coefficient Equality
-- ============================================================================

/-- Finite set of small rooted periodic Ursell families of `k` polymers (`k ≥ 1`) with root `r`
and exact total size `n` (`n + 2 ≤ R`). -/
def perRootedUrsellFinset (S : SpatialSlice) (R : ℕ) [NeZero R] (k : ℕ) [NeZero k]
    (n : ℕ) (hnR : n + 2 ≤ R) (r : PerPlaq S R) :
    Finset (SmallRootedPerUrsell S R k r) := by
  classical
  let base := (Finset.univ : Finset (Fin k → Finset (PerPlaq S R))).filter fun fam =>
    r ∈ fam 0 ∧ (∀ i, (fam i).Nonempty) ∧ (∀ i, PerLinkConnected S R (fam i)) ∧
      IndexGraphConnected (perFamilyIncompat S R fam) ∧ familyTotalSize fam = n
  exact base.attach.image fun f =>
    let hf := (Finset.mem_filter.mp f.2).2
    { fam := f.1
      root_mem := hf.1
      mem_nonempty := hf.2.1
      mem_conn := hf.2.2.1
      fam_conn := hf.2.2.2.1
      total_size_le := hf.2.2.2.2 ▸ hnR }

lemma mem_perRootedUrsellFinset_iff (S : SpatialSlice) (R : ℕ) [NeZero R] (k : ℕ) [NeZero k]
    (n : ℕ) (hnR : n + 2 ≤ R) (r : PerPlaq S R) (U : SmallRootedPerUrsell S R k r) :
    U ∈ perRootedUrsellFinset S R k n hnR r ↔ familyTotalSize U.fam = n := by
  classical
  unfold perRootedUrsellFinset
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨fam, hfam, rfl⟩
    exact (Finset.mem_filter.mp hfam).2.2.2.2.2
  · intro hsz
    refine ⟨U.fam, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      U.root_mem, U.mem_nonempty, U.mem_conn, U.fam_conn, hsz⟩, ?_⟩
    ext i; rfl

/-- Rooted periodic Ursell sum at root `r : PerPlaq S R` with first-polymer weighting `1 / |U 0|`. -/
def perRootedUrsellSum (S : SpatialSlice) (R : ℕ) [NeZero R] (β : ℝ) (k : ℕ) [NeZero k]
    (n : ℕ) (hnR : n + 2 ≤ R) (r : PerPlaq S R) : ℂ := by
  classical
  exact ∑ U ∈ perRootedUrsellFinset S R k n hnR r,
    ((ursellWeight (perFamilyIncompat S R U.fam) : ℂ) / ((U.fam 0).card : ℂ)) *
      ∏ i : Fin k, (perPolymerWeight S R β (U.fam i) : ℂ)

/-- Time-shift invariance of `perRootedUrsellSum` on `T_R`. -/
lemma perRootedUrsellSum_shiftPerPlaq (S : SpatialSlice) (R : ℕ) [NeZero R]
    (hp0 : Function.Injective S.p0) (β : ℝ) (k : ℕ) [NeZero k]
    (n : ℕ) (hnR : n + 2 ≤ R) (τ : Fin R) (r : PerPlaq S R) :
    perRootedUrsellSum S R β k n hnR (shiftPerPlaq τ r) =
      perRootedUrsellSum S R β k n hnR r := by
  classical
  unfold perRootedUrsellSum
  -- Construct the shift bijection `SmallRootedPerUrsell ... r → SmallRootedPerUrsell ... (shift τ r)`
  have hshift_incompat : ∀ (fam : Fin k → Finset (PerPlaq S R)) (i j : Fin k),
      perFamilyIncompat S R (fun a => (fam a).image (shiftPerPlaq τ)) i j ↔
      perFamilyIncompat S R fam i j := by
    intro fam i j
    simp only [perFamilyIncompat, perSupportLinks_image_shiftPerPlaq, Finset.not_disjoint_iff,
      Finset.mem_image]
    constructor
    · rintro ⟨ℓ, ⟨ℓ₁, h₁, rfl⟩, ⟨ℓ₂, h₂, h12⟩⟩
      exact ⟨ℓ₁, h₁, (shiftPerLink τ).injective h12 ▸ h₂⟩
    · rintro ⟨ℓ, h₁, h₂⟩
      exact ⟨shiftPerLink τ ℓ, ⟨ℓ, h₁, rfl⟩, ⟨ℓ, h₂, rfl⟩⟩
  let shiftU : SmallRootedPerUrsell S R k r → SmallRootedPerUrsell S R k (shiftPerPlaq τ r) :=
    fun U =>
      { fam := fun i => (U.fam i).image (shiftPerPlaq τ)
        root_mem := Finset.mem_image.mpr ⟨r, U.root_mem, rfl⟩
        mem_nonempty := fun i => (U.mem_nonempty i).image _
        mem_conn := fun i => perLinkConnected_image_shiftPerPlaq τ (U.mem_conn i)
        fam_conn := fun I hI hJ => by
          rcases U.fam_conn I hI hJ with ⟨i, hi, j, hj, hinc⟩
          exact ⟨i, hi, j, hj, (hshift_incompat U.fam i j).mpr hinc⟩
        total_size_le := by
          have hsz : familyTotalSize (fun i => (U.fam i).image (shiftPerPlaq τ)) =
              familyTotalSize U.fam :=
            Finset.sum_congr rfl fun i _ => Finset.card_image_of_injective _ (shiftPerPlaq τ).injective
          rw [hsz]; exact U.total_size_le }
  symm
  refine Finset.sum_nbij shiftU ?_ ?_ ?_ ?_
  · intro U hU
    rw [mem_perRootedUrsellFinset_iff] at hU ⊢
    have hsz : familyTotalSize (shiftU U).fam = familyTotalSize U.fam :=
      Finset.sum_congr rfl fun i _ => Finset.card_image_of_injective _ (shiftPerPlaq τ).injective
    rw [hsz]; exact hU
  · intro U₁ _ U₂ _ h
    apply SmallRootedPerUrsell.ext
    funext i
    have hi : (U₁.fam i).image (shiftPerPlaq τ) = (U₂.fam i).image (shiftPerPlaq τ) :=
      congrFun (congrArg SmallRootedPerUrsell.fam h) i
    ext p
    have hp : shiftPerPlaq τ p ∈ (U₁.fam i).image (shiftPerPlaq τ) ↔
        shiftPerPlaq τ p ∈ (U₂.fam i).image (shiftPerPlaq τ) := by rw [hi]
    simp only [Finset.mem_image] at hp
    constructor
    · intro h1; rcases hp.mp ⟨p, h1, rfl⟩ with ⟨q, hq, hqp⟩; exact (shiftPerPlaq τ).injective hqp ▸ hq
    · intro h2; rcases hp.mpr ⟨p, h2, rfl⟩ with ⟨q, hq, hqp⟩; exact (shiftPerPlaq τ).injective hqp ▸ hq
  · intro W hW
    rw [Finset.mem_coe, mem_perRootedUrsellFinset_iff] at hW
    -- Invert by shifting by `-τ`
    have hsym_eq : ∀ p : PerPlaq S R, (shiftPerPlaq τ).symm p = shiftPerPlaq (-τ) p := by
      intro p; cases p <;> simp [shiftPerPlaq, sub_eq_add_neg]
    let U : SmallRootedPerUrsell S R k r :=
      { fam := fun i => (W.fam i).image (shiftPerPlaq (-τ))
        root_mem := Finset.mem_image.mpr ⟨shiftPerPlaq τ r, W.root_mem, by
          rw [← hsym_eq]; exact Equiv.symm_apply_apply _ _⟩
        mem_nonempty := fun i => (W.mem_nonempty i).image _
        mem_conn := fun i => perLinkConnected_image_shiftPerPlaq (-τ) (W.mem_conn i)
        fam_conn := fun I hI hJ => by
          rcases W.fam_conn I hI hJ with ⟨i, hi, j, hj, hinc⟩
          refine ⟨i, hi, j, hj, ?_⟩
          simp only [perFamilyIncompat, perSupportLinks_image_shiftPerPlaq, Finset.not_disjoint_iff,
            Finset.mem_image] at hinc ⊢
          rcases hinc with ⟨ℓ, h₁, h₂⟩
          exact ⟨shiftPerLink (-τ) ℓ, ⟨ℓ, h₁, rfl⟩, ⟨ℓ, h₂, rfl⟩⟩
        total_size_le := by
          have hsz : familyTotalSize (fun i => (W.fam i).image (shiftPerPlaq (-τ))) =
              familyTotalSize W.fam :=
            Finset.sum_congr rfl fun i _ => Finset.card_image_of_injective _ (shiftPerPlaq (-τ)).injective
          rw [hsz]; exact W.total_size_le }
    refine ⟨U, Finset.mem_coe.mpr ((mem_perRootedUrsellFinset_iff _ _ _ _ _ _ _).mpr ?_), ?_⟩
    · have hsz : familyTotalSize U.fam = familyTotalSize W.fam :=
        Finset.sum_congr rfl fun i _ => Finset.card_image_of_injective _ (shiftPerPlaq (-τ)).injective
      rw [hsz, hW]
    · apply SmallRootedPerUrsell.ext
      funext i
      ext p
      simp only [shiftU, U, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨q, hqW, rfl⟩, rfl⟩
        have : shiftPerPlaq τ (shiftPerPlaq (-τ) q) = q := by
          rw [← hsym_eq]; exact Equiv.apply_symm_apply _ _
        rwa [this]
      · intro hpW
        refine ⟨shiftPerPlaq (-τ) p, ⟨p, hpW, rfl⟩, ?_⟩
        rw [← hsym_eq]; exact Equiv.apply_symm_apply _ _
  · intro U _
    have hgraph : perFamilyIncompat S R (shiftU U).fam = perFamilyIncompat S R U.fam := by
      funext i j; exact propext (hshift_incompat U.fam i j)
    have hcard0 : ((shiftU U).fam 0).card = (U.fam 0).card :=
      Finset.card_image_of_injective _ (shiftPerPlaq τ).injective
    have hprod : ∏ i : Fin k, (perPolymerWeight S R β ((shiftU U).fam i) : ℂ) =
        ∏ i : Fin k, (perPolymerWeight S R β (U.fam i) : ℂ) :=
      Finset.prod_congr rfl fun i _ => by
        dsimp only [shiftU]
        rw [perPolymerWeight_image_shiftPerPlaq S R hp0 β τ (U.fam i)]
    rw [hcard0, hprod, hgraph]

/-- **First-Polymer Rooting Identity on `T_R`:**
For `1 ≤ n` and `n + 2 ≤ R`, `canonicalLogCoeff (perComplexPolymerZ S R β univ) n` equals
`R` times the slice-`0` rooted Ursell sum. -/
theorem canonicalLogCoeff_perComplexPolymerZ_eq_R_mul_slice0 (S : SpatialSlice) (R : ℕ) [NeZero R]
    [DecidableRel (perPolymerIncompat S R)]
    (hp0 : Function.Injective S.p0) (β : ℝ) {n : ℕ} (hn : 1 ≤ n) (hnR : n + 2 ≤ R) :
    canonicalLogCoeff (perComplexPolymerZ S R β Finset.univ) n =
      (R : ℂ) * ∑ k ∈ Finset.Icc 1 n, ((Nat.factorial k : ℂ)⁻¹) *
        if hk : 1 ≤ k then
          letI : NeZero k := ⟨Nat.ne_of_gt hk⟩
          (∑ q : S.Plaq, perRootedUrsellSum S R β k n hnR (.spatial 0 q)) +
          (∑ e : S.Edge, perRootedUrsellSum S R β k n hnR (.temporal 0 e))
        else 0 := by
  classical
  have hrefl : ∀ Γ ∈ perPolymers S R Finset.univ, perPolymerIncompat S R Γ Γ := fun Γ hΓ => by
    rcases perSupportLinks_nonempty ((mem_perPolymers_iff S R Finset.univ Γ).mp hΓ).2.2 with ⟨ℓ, hℓ⟩
    exact Finset.not_disjoint_iff.mpr ⟨ℓ, hℓ, hℓ⟩
  have hsz : ∀ Γ ∈ perPolymers S R Finset.univ, 1 ≤ Γ.card := fun Γ hΓ =>
    Finset.one_le_card.mpr ((mem_perPolymers_iff S R Finset.univ Γ).mp hΓ).2.2
  have hperZ : perComplexPolymerZ S R β Finset.univ =
      complexPolymerZ (perPolymerIncompat S R) (fun Γ => (perPolymerWeight S R β Γ : ℂ))
        Finset.card (perPolymers S R Finset.univ) := rfl
  rw [hperZ, canonicalLogCoeff_complexPolymerZ_eq_ursell_sum
    (incompat := perPolymerIncompat S R) (fun _ _ h => perPolymerIncompat_symm S R h)
    (fun Γ => (perPolymerWeight S R β Γ : ℂ)) Finset.card (perPolymers S R Finset.univ)
    hrefl hsz hn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [dif_pos hk1]
  letI : NeZero k := ⟨Nat.ne_of_gt hk1⟩
  -- Step 1: Multiply each `Γ ∈ connectedUrsellTuples` by `1 = ∑ r ∈ (Γ 0).1, (|(Γ 0).1| : ℂ)⁻¹`
  -- and swap sums with `r : PerPlaq S R`.
  have hroot_sum :
      (∑ Γ ∈ connectedUrsellTuples (perPolymerIncompat S R) Finset.card
          (perPolymers S R Finset.univ) k n,
        (ursellWeight (fun i j => perPolymerIncompat S R (Γ i).1 (Γ j).1) : ℂ) *
          ∏ i : Fin k, (perPolymerWeight S R β (Γ i).1 : ℂ)) =
      ∑ r : PerPlaq S R, perRootedUrsellSum S R β k n hnR r := by
    have hone : ∀ Γ ∈ connectedUrsellTuples (perPolymerIncompat S R) Finset.card
        (perPolymers S R Finset.univ) k n,
        (ursellWeight (fun i j => perPolymerIncompat S R (Γ i).1 (Γ j).1) : ℂ) *
          ∏ i : Fin k, (perPolymerWeight S R β (Γ i).1 : ℂ) =
        ∑ r : PerPlaq S R,
          if r ∈ (Γ 0).1 then
            ((ursellWeight (fun i j => perPolymerIncompat S R (Γ i).1 (Γ j).1) : ℂ) /
              (((Γ 0).1).card : ℂ)) * ∏ i : Fin k, (perPolymerWeight S R β (Γ i).1 : ℂ)
          else 0 := by
      intro Γ _
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ : Finset (PerPlaq S R)).filter (fun r => r ∈ (Γ 0).1) = (Γ 0).1 := by
        ext r; simp
      rw [hfilt, Finset.sum_const, nsmul_eq_mul]
      have hpos : ((Γ 0).1).card ≠ 0 :=
        Finset.card_ne_zero.mpr ((mem_perPolymers_iff S R Finset.univ (Γ 0).1).mp (Γ 0).2).2.2
      have hne : (((Γ 0).1).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos
      field_simp [hne]
    rw [Finset.sum_congr rfl hone, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_filter]
    unfold perRootedUrsellSum
    -- Bijection between `(connectedUrsellTuples ...).filter (r ∈ (Γ 0).1)` and `perRootedUrsellFinset ... r`
    refine Finset.sum_nbij (fun Γ =>
      if h : Γ ∈ (connectedUrsellTuples (perPolymerIncompat S R) Finset.card
          (perPolymers S R Finset.univ) k n).filter (fun Γ => r ∈ (Γ 0).1) then
        let hc := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
        { fam := fun i => (Γ i).1
          root_mem := (Finset.mem_filter.mp h).2
          mem_nonempty := fun i => ((mem_perPolymers_iff S R Finset.univ (Γ i).1).mp (Γ i).2).2.2
          mem_conn := fun i => ((mem_perPolymers_iff S R Finset.univ (Γ i).1).mp (Γ i).2).2.1
          fam_conn := hc.2
          total_size_le := by
            show (∑ i, (Γ i).1.card) + 2 ≤ R
            rw [hc.1]
            exact hnR }
      else
        { fam := fun _ => {r}
          root_mem := Finset.mem_singleton_self r
          mem_nonempty := fun _ => Finset.singleton_nonempty r
          mem_conn := fun _ A hA hAne hBne => by
            rcases hAne with ⟨a, ha⟩; rcases hBne with ⟨b, hb⟩
            have ha' : a = r := Finset.mem_singleton.mp (hA ha)
            have hb' : b = r := Finset.mem_singleton.mp (Finset.mem_sdiff.mp hb).1
            exact absurd (hb' ▸ ha' ▸ ha) (Finset.mem_sdiff.mp hb).2
          fam_conn := fun I hI hJ => by
            rcases hI with ⟨i, hi⟩; rcases hJ with ⟨j, hj⟩
            rcases perPlaqLinks_nonempty S R r with ⟨ℓ, hℓ⟩
            exact ⟨i, hi, j, hj, Finset.not_disjoint_iff.mpr
              ⟨ℓ, Finset.mem_biUnion.mpr ⟨r, Finset.mem_singleton_self r, hℓ⟩,
                Finset.mem_biUnion.mpr ⟨r, Finset.mem_singleton_self r, hℓ⟩⟩⟩
          total_size_le := by
            -- Unused fallback branch (only evaluated when `h` holds)
            have : familyTotalSize (fun _ : Fin k => ({r} : Finset (PerPlaq S R))) = k := by
              simp [familyTotalSize]
            rw [this]
            have : k ≤ n := (Finset.mem_Icc.mp hk).2
            omega }) ?_ ?_ ?_ ?_
    · intro Γ hΓ
      rw [dif_pos hΓ, mem_perRootedUrsellFinset_iff]
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hΓ).1).2.1
    · intro Γ₁ h₁ Γ₂ h₂ heq
      have h₁' := Finset.mem_coe.mp h₁
      have h₂' := Finset.mem_coe.mp h₂
      dsimp only at heq
      rw [dif_pos h₁', dif_pos h₂'] at heq
      funext i
      exact Subtype.ext (congrFun (congrArg SmallRootedPerUrsell.fam heq) i)
    · intro U hU
      rw [Finset.mem_coe, mem_perRootedUrsellFinset_iff] at hU
      let Γ : Fin k → {Δ // Δ ∈ perPolymers S R Finset.univ} := fun i =>
        ⟨U.fam i, (mem_perPolymers_iff S R Finset.univ (U.fam i)).mpr
          ⟨Finset.subset_univ _, U.mem_conn i, U.mem_nonempty i⟩⟩
      have hΓmem : Γ ∈ (connectedUrsellTuples (perPolymerIncompat S R) Finset.card
          (perPolymers S R Finset.univ) k n).filter (fun Γ => r ∈ (Γ 0).1) := by
        refine Finset.mem_filter.mpr ⟨?_, U.root_mem⟩
        unfold connectedUrsellTuples
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU, U.fam_conn⟩
      refine ⟨Γ, Finset.mem_coe.mpr hΓmem, ?_⟩
      dsimp only
      rw [dif_pos hΓmem]
    · intro Γ hΓ
      dsimp only
      rw [dif_pos hΓ]
      rfl
  -- Step 2: Split `∑ r : PerPlaq S R` over `Fin R × S.Plaq` and `Fin R × S.Edge`,
  -- and use `perRootedUrsellSum_shiftPerPlaq` to factor out `(R : ℂ)`!
  have hsum_R :
      (∑ r : PerPlaq S R, perRootedUrsellSum S R β k n hnR r) =
      (R : ℂ) * ((∑ q : S.Plaq, perRootedUrsellSum S R β k n hnR (.spatial 0 q)) +
        (∑ e : S.Edge, perRootedUrsellSum S R β k n hnR (.temporal 0 e))) := by
    rw [← (perPlaqEquivSum S R).symm.sum_comp, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hsp : ∀ (t : Fin R) (q : S.Plaq),
        perRootedUrsellSum S R β k n hnR ((perPlaqEquivSum S R).symm (Sum.inl (t, q))) =
        perRootedUrsellSum S R β k n hnR (.spatial 0 q) := fun t q => by
      have heq : (perPlaqEquivSum S R).symm (Sum.inl (t, q)) = shiftPerPlaq t (.spatial 0 q) := by
        simp [perPlaqEquivSum, shiftPerPlaq]
      rw [heq, perRootedUrsellSum_shiftPerPlaq S R hp0 β k n hnR t]
    have htm : ∀ (t : Fin R) (e : S.Edge),
        perRootedUrsellSum S R β k n hnR ((perPlaqEquivSum S R).symm (Sum.inr (t, e))) =
        perRootedUrsellSum S R β k n hnR (.temporal 0 e) := fun t e => by
      have heq : (perPlaqEquivSum S R).symm (Sum.inr (t, e)) = shiftPerPlaq t (.temporal 0 e) := by
        simp [perPlaqEquivSum, shiftPerPlaq]
      rw [heq, perRootedUrsellSum_shiftPerPlaq S R hp0 β k n hnR t]
    simp_rw [hsp, htm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hroot_sum, hsum_R]
  ring

/-- **Exact Rooted Lift Comparison Across Two Periods `R, R' ≥ n + 2` at Slice `0`:**
Using `rootedSmallUrsellEquiv` at anchor `t₀ = 0`, both `perRootedUrsellSum S R` and
`perRootedUrsellSum S R'` equal the exact same finite sum over cylinder families rooted at
`mkCylPlaqAt r 0 = mkCylPlaqAt r' 0`, hence equal each other! -/
lemma perRootedUrsellSum_eq_across_periods (S : SpatialSlice)
    {R R' : ℕ} [NeZero R] [NeZero R']
    (hp0 : Function.Injective S.p0) (β : ℝ) (k : ℕ) [NeZero k]
    (n : ℕ) (hnR : n + 2 ≤ R) (hnR' : n + 2 ≤ R')
    (r : PerPlaq S R) (r' : PerPlaq S R')
    (hr0 : perPlaqBaseTime r = 0) (hr'0 : perPlaqBaseTime r' = 0)
    (hmk : mkCylPlaqAt r 0 = mkCylPlaqAt r' 0) :
    perRootedUrsellSum S R β k n hnR r = perRootedUrsellSum S R' β k n hnR' r' := by
  classical
  have ht₀ : timeMod R 0 = perPlaqBaseTime r := by rw [hr0]; simp [timeMod]
  have ht₀' : timeMod R' 0 = perPlaqBaseTime r' := by rw [hr'0]; simp [timeMod]
  -- Helper: for any period `P ≥ n + 2`, `liftUrsellFamily` preserves each member's cardinality
  have hlift_card : ∀ (P : ℕ) [NeZero P] (rP : PerPlaq S P)
      (htP : timeMod P 0 = perPlaqBaseTime rP) (U : SmallRootedPerUrsell S P k rP) (i : Fin k),
      (((rootedSmallUrsellEquiv rP htP) U).fam i).card = (U.fam i).card := by
    intro P _ rP htP U i
    have hcard := Finset.card_image_of_injective (U.fam i).attach
      (fun a b hab => by
        have hproj : projPlaq S P (reverseLiftPlaq S P (perFamilyUnion U.fam) U.union_conn rP
            (mem_perFamilyUnion_of_mem 0 U.root_mem) 0 a.1 (mem_perFamilyUnion_of_mem i a.2)) =
          projPlaq S P (reverseLiftPlaq S P (perFamilyUnion U.fam) U.union_conn rP
            (mem_perFamilyUnion_of_mem 0 U.root_mem) 0 b.1 (mem_perFamilyUnion_of_mem i b.2)) :=
          congrArg (projPlaq S P) hab
        have ha := reverseLiftPlaq_proj U.three_le_R U.union_conn
          (mem_perFamilyUnion_of_mem 0 U.root_mem) (mem_perFamilyUnion_of_mem i a.2) htP
        have hb := reverseLiftPlaq_proj U.three_le_R U.union_conn
          (mem_perFamilyUnion_of_mem 0 U.root_mem) (mem_perFamilyUnion_of_mem i b.2) htP
        exact Subtype.ext (ha.symm.trans (hproj.trans hb)))
    simpa [rootedSmallUrsellEquiv, liftUrsellFamily, liftUrsellMember] using hcard
  -- Helper: rewrite `perRootedUrsellSum` as a sum over the image finset in `Fin k → Finset (CylPlaq S)`
  have htoCyl : ∀ (P : ℕ) [NeZero P] (hnP : n + 2 ≤ P) (rP : PerPlaq S P)
      (htP : timeMod P 0 = perPlaqBaseTime rP),
      perRootedUrsellSum S P β k n hnP rP =
      ∑ fam ∈ (perRootedUrsellFinset S P k n hnP rP).image
          (fun U => ((rootedSmallUrsellEquiv rP htP) U).fam),
        ((ursellWeight (cylFamilyIncompat S fam) : ℂ) / ((fam 0).card : ℂ)) *
          ∏ i : Fin k, (cylPolymerWeight S β (fam i) : ℂ) := by
    intro P _ hnP rP htP
    unfold perRootedUrsellSum
    refine Finset.sum_nbij (fun U => ((rootedSmallUrsellEquiv rP htP) U).fam) ?_ ?_ ?_ ?_
    · intro U hU; exact Finset.mem_image.mpr ⟨U, hU, rfl⟩
    · intro U₁ _ U₂ _ h
      have hW : (rootedSmallUrsellEquiv rP htP) U₁ = (rootedSmallUrsellEquiv rP htP) U₂ := by
        apply SmallRootedCylUrsell.ext; exact h
      exact (rootedSmallUrsellEquiv rP htP).injective hW
    · intro fam hfam
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hfam) with ⟨U, hU, rfl⟩
      exact ⟨U, Finset.mem_coe.mpr hU, rfl⟩
    · intro U _
      have hgraph : perFamilyIncompat S P U.fam =
          cylFamilyIncompat S ((rootedSmallUrsellEquiv rP htP) U).fam := by
        funext i j
        exact propext (liftUrsellMember_incompat_iff U htP i j)
      have hcard0 : (((rootedSmallUrsellEquiv rP htP) U).fam 0).card = (U.fam 0).card :=
        hlift_card P rP htP U 0
      have hprod : ∏ i : Fin k, (perPolymerWeight S P β (U.fam i) : ℂ) =
          ∏ i : Fin k, (cylPolymerWeight S β (((rootedSmallUrsellEquiv rP htP) U).fam i) : ℂ) := by
        have hR := liftUrsellFamily_prod_activity_eq hp0 β U htP
        have hC : ((∏ i : Fin k, perPolymerWeight S P β (U.fam i) : ℝ) : ℂ) =
            ((∏ i : Fin k, cylPolymerWeight S β ((liftUrsellFamily U htP).fam i) : ℝ) : ℂ) :=
          congrArg (fun x : ℝ => (x : ℂ)) hR
        simpa [rootedSmallUrsellEquiv] using hC
      rw [hcard0, hprod]
      congr 2
      exact congrArg (fun (G : Fin k → Fin k → Prop) => (ursellWeight G : ℂ)) hgraph
  rw [htoCyl R hnR r ht₀, htoCyl R' hnR' r' ht₀']
  -- Prove the two cylinder image finsets are IDENTICAL!
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext fam
  simp only [Finset.mem_image, mem_perRootedUrsellFinset_iff]
  constructor
  · rintro ⟨U, hszU, rfl⟩
    let W := (rootedSmallUrsellEquiv r ht₀) U
    have hszW : familyTotalSize W.fam = n := by
      have : familyTotalSize W.fam = familyTotalSize U.fam :=
        Finset.sum_congr rfl fun i _ => hlift_card R r ht₀ U i
      rw [this, hszU]
    let W' : SmallRootedCylUrsell S R' k (mkCylPlaqAt r' 0) :=
      { fam := W.fam
        root_mem := hmk ▸ W.root_mem
        mem_nonempty := W.mem_nonempty
        mem_conn := W.mem_conn
        fam_conn := W.fam_conn
        total_size_le := hszW ▸ hnR' }
    let U' := (rootedSmallUrsellEquiv r' ht₀').symm W'
    refine ⟨U', ?_, ?_⟩
    · have h1 : (rootedSmallUrsellEquiv r' ht₀') U' = W' :=
        (rootedSmallUrsellEquiv r' ht₀').apply_symm_apply W'
      have h2 : familyTotalSize ((rootedSmallUrsellEquiv r' ht₀') U').fam = familyTotalSize U'.fam :=
        Finset.sum_congr rfl fun i _ => hlift_card R' r' ht₀' U' i
      rw [← h2, h1]; exact hszW
    · have h1 : (rootedSmallUrsellEquiv r' ht₀') U' = W' :=
        (rootedSmallUrsellEquiv r' ht₀').apply_symm_apply W'
      rw [h1]
  · rintro ⟨U', hszU', rfl⟩
    let W' := (rootedSmallUrsellEquiv r' ht₀') U'
    have hszW' : familyTotalSize W'.fam = n := by
      have : familyTotalSize W'.fam = familyTotalSize U'.fam :=
        Finset.sum_congr rfl fun i _ => hlift_card R' r' ht₀' U' i
      rw [this, hszU']
    let W : SmallRootedCylUrsell S R k (mkCylPlaqAt r 0) :=
      { fam := W'.fam
        root_mem := hmk.symm ▸ W'.root_mem
        mem_nonempty := W'.mem_nonempty
        mem_conn := W'.mem_conn
        fam_conn := W'.fam_conn
        total_size_le := hszW' ▸ hnR }
    let U := (rootedSmallUrsellEquiv r ht₀).symm W
    refine ⟨U, ?_, ?_⟩
    · have h1 : (rootedSmallUrsellEquiv r ht₀) U = W :=
        (rootedSmallUrsellEquiv r ht₀).apply_symm_apply W
      have h2 : familyTotalSize ((rootedSmallUrsellEquiv r ht₀) U).fam = familyTotalSize U.fam :=
        Finset.sum_congr rfl fun i _ => hlift_card R r ht₀ U i
      rw [← h2, h1]; exact hszW'
    · have h1 : (rootedSmallUrsellEquiv r ht₀) U = W :=
        (rootedSmallUrsellEquiv r ht₀).apply_symm_apply W
      rw [h1]

/-- **MAIN THEOREM 1 (Exact Per-Time Taylor Coefficient Equality Across Periods `R, R' ≥ n + 2`):**
For EVERY spatial slice `S` with injective `S.p0`, EVERY `β : ℝ`, EVERY `n : ℕ`, and
EVERY `R, R' : ℕ` (`[NeZero R]`, `[NeZero R']`) with `n + 2 ≤ R` and `n + 2 ≤ R'`:
  `(1 / (R : ℂ)) * canonicalLogCoeff (perComplexPolymerZ S R β Finset.univ) n`
  `= (1 / (R' : ℂ)) * canonicalLogCoeff (perComplexPolymerZ S R' β Finset.univ) n`. -/
theorem per_time_canonicalLogCoeff_eq_of_ge (S : SpatialSlice)
    {R R' : ℕ} [NeZero R] [NeZero R']
    [DecidableRel (perPolymerIncompat S R)]
    [DecidableRel (perPolymerIncompat S R')]
    (hp0 : Function.Injective S.p0) (β : ℝ) {n : ℕ}
    (hnR : n + 2 ≤ R) (hnR' : n + 2 ≤ R') :
    (1 / (R : ℂ)) * canonicalLogCoeff (perComplexPolymerZ S R β Finset.univ) n =
      (1 / (R' : ℂ)) * canonicalLogCoeff (perComplexPolymerZ S R' β Finset.univ) n := by
  cases n with
  | zero =>
    simp [canonicalLogCoeff]
  | succ m =>
    have hn : 1 ≤ m + 1 := Nat.succ_pos m
    have hR_ne : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne R)
    have hR'_ne : (R' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne R')
    rw [canonicalLogCoeff_perComplexPolymerZ_eq_R_mul_slice0 S R hp0 β hn hnR,
      canonicalLogCoeff_perComplexPolymerZ_eq_R_mul_slice0 S R' hp0 β hn hnR']
    rw [← mul_assoc, one_div_mul_cancel hR_ne, one_mul,
      ← mul_assoc, one_div_mul_cancel hR'_ne, one_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [dif_pos hk1, dif_pos hk1]
    letI : NeZero k := ⟨Nat.ne_of_gt hk1⟩
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun q _ =>
        perRootedUrsellSum_eq_across_periods S hp0 β k (m + 1) hnR hnR'
          (.spatial 0 q) (.spatial 0 q) rfl rfl rfl
    · refine Finset.sum_congr rfl fun e _ =>
        perRootedUrsellSum_eq_across_periods S hp0 β k (m + 1) hnR hnR'
          (.temporal 0 e) (.temporal 0 e) rfl rfl rfl

-- ============================================================================
-- Section 3: Common-Cutoff Cauchy Comparison & `R' → ∞` Pressure Error Bound
-- ============================================================================

/-- Normalization identity on `spatialTorus3D L × T_R`:
`seamGaugeProjectedCyclicKernelIntegral (spatialTorus3D L) β R` equals `wilsonZ` on `Finset.univ`. -/
lemma spatialTorus3D_seamGauge_eq_wilsonZ (L R : ℕ) [NeZero L] [NeZero R]
    [DecidableEq (Plaq (perSrc (spatialTorus3D L) R) (perDst (spatialTorus3D L) R))]
    (β : ℝ) :
    seamGaugeProjectedCyclicKernelIntegral (spatialTorus3D L) β R =
      wilsonZ (prodHaar (PerLink (spatialTorus3D L) R) su2HaarOnSU2) β
        ((Finset.univ : Finset (PerPlaq (spatialTorus3D L) R)).image
          (perPlaqToPlaq (spatialTorus3D L) R)) := by
  rw [← full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral,
    ← wilsonZ_perLink_eq_full4DPeriodicWilsonPartition (spatialTorus3D L) R
      (spatialTorus3D_p0_injective L) β]
  congr 1
  ext q
  simp [allPerPlaqs]

/-- Per-period Cauchy tail bound at an ARBITRARY cutoff `N : ℕ` on `spatialTorus3D L × T_P`. -/
private lemma spatialTorus3D_per_period_cauchy_tail_at_cutoff_of_kp (L P : ℕ) [NeZero L] [NeZero P]
    [DecidableEq (Plaq (perSrc (spatialTorus3D L) P) (perDst (spatialTorus3D L) P))]
    [DecidableRel (perPolymerIncompat (spatialTorus3D L) P)]
    {r β c : ℝ} (hr : 1 < r) (N : ℕ)
    (hkp : ComplexKPCondition (perPolymerIncompat (spatialTorus3D L) P)
      (fun Γ => (perPolymerWeight (spatialTorus3D L) P β Γ : ℂ)) Finset.card
      (fun Γ => (Γ.card : ℝ)) r (perPolymers (spatialTorus3D L) P Finset.univ))
    (hvol : ∑ Γ ∈ perPolymers (spatialTorus3D L) P Finset.univ,
      r ^ Γ.card * |perPolymerWeight (spatialTorus3D L) P β Γ| * Real.exp (Γ.card : ℝ) ≤
      ((Finset.univ : Finset (PerPlaq (spatialTorus3D L) P)).card : ℝ) * c) :
    let Λ := (Finset.univ : Finset (PerPlaq (spatialTorus3D L) P))
    let ZP := seamGaugeProjectedCyclicKernelIntegral (spatialTorus3D L) β P
    0 < ZP ∧
    |(Real.log ZP / (P : ℝ)) - 6 * (L : ℝ) ^ 3 * Real.log (wilsonCharCoeff β 0) -
      ((1 / (P : ℂ)) * ∑ n ∈ Finset.range (N + 1),
        canonicalLogCoeff (perComplexPolymerZ (spatialTorus3D L) P β Λ) n).re| ≤
      ((9 * c) * (L : ℝ) ^ 3) / (r ^ N * (r - 1)) := by
  intro Λ ZP
  have hcard : Λ.card = 6 * L ^ 3 * P := spatialTorus3D_allPerPlaqs_card L P
  have hrefl : ∀ Γ ∈ perPolymers (spatialTorus3D L) P Λ,
      perPolymerIncompat (spatialTorus3D L) P Γ Γ := fun Γ hΓ => by
    rcases perSupportLinks_nonempty ((mem_perPolymers_iff _ _ _ _).mp hΓ).2.2 with ⟨ℓ, hℓ⟩
    exact Finset.not_disjoint_iff.mpr ⟨ℓ, hℓ, hℓ⟩
  have hsz : ∀ Γ ∈ perPolymers (spatialTorus3D L) P Λ, 1 ≤ Γ.card := fun Γ hΓ =>
    Finset.one_le_card.mpr ((mem_perPolymers_iff _ _ _ _).mp hΓ).2.2
  rcases complex_kp_holomorphic_log_and_cauchy_tail (incompat := perPolymerIncompat (spatialTorus3D L) P)
      (fun _ _ h => perPolymerIncompat_symm _ _ h)
      (perPolymerWeight (spatialTorus3D L) P β) Finset.card (fun Γ => (Γ.card : ℝ))
      hr (perPolymers (spatialTorus3D L) P Λ) hrefl hsz hkp with
    ⟨hpoly_pos, g, hg_diff, hg_exp, hg_zero, _, htail_all⟩
  have hZ_eq := perWilsonZ_div_c0_pow_eq_polymerZ (spatialTorus3D L) P
    (spatialTorus3D_p0_injective L) Λ β
  have hZP_eq : ZP = wilsonZ (prodHaar (PerLink (spatialTorus3D L) P) su2HaarOnSU2) β
      (Λ.image (perPlaqToPlaq (spatialTorus3D L) P)) :=
    spatialTorus3D_seamGauge_eq_wilsonZ L P β
  have hc0_pos : 0 < wilsonCharCoeff β 0 := wilsonCharCoeff_zero_pos β
  have hc0_pow_pos : 0 < (wilsonCharCoeff β 0) ^ Λ.card := pow_pos hc0_pos _
  have hZratio_pos : 0 < ZP / (wilsonCharCoeff β 0) ^ Λ.card := by
    rw [hZP_eq, hZ_eq]; exact hpoly_pos
  have hZP_pos : 0 < ZP := by
    have := mul_pos hZratio_pos hc0_pow_pos
    rwa [div_mul_cancel₀ _ hc0_pow_pos.ne'] at this
  refine ⟨hZP_pos, ?_⟩
  -- Identify `taylorCoeff g n = canonicalLogCoeff (perComplexPolymerZ ...) n` via S1!
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hcoeff_eq : ∀ n : ℕ, taylorCoeff g n =
      canonicalLogCoeff (perComplexPolymerZ (spatialTorus3D L) P β Λ) n := fun n =>
    taylorCoeff_eq_canonicalLogCoeff hr0 (hg_diff.mono ball_subset_closedBall)
      (fun z hz => hg_exp z (ball_subset_closedBall hz)) hg_zero n
  have htailN := htail_all N
  rw [← hZ_eq, ← hZP_eq] at htailN
  simp_rw [hcoeff_eq] at htailN
  have hcard_R : (Λ.card : ℝ) = 6 * (L : ℝ) ^ 3 * (P : ℝ) := by exact_mod_cast hcard
  have hnum_le :
      (3 / 2 : ℝ) * ∑ Γ ∈ perPolymers (spatialTorus3D L) P Λ,
          r ^ Γ.card * |perPolymerWeight (spatialTorus3D L) P β Γ| * Real.exp (Γ.card : ℝ) ≤
        (9 * c) * (L : ℝ) ^ 3 * (P : ℝ) := by
    have h1 : (3 / 2 : ℝ) * ((Λ.card : ℝ) * c) = (9 * c) * (L : ℝ) ^ 3 * (P : ℝ) := by
      rw [hcard_R]; ring
    rw [← h1]
    exact mul_le_mul_of_nonneg_left hvol (by norm_num)
  have hden_pos : 0 < r ^ N * (r - 1) := mul_pos (pow_pos hr0 N) (sub_pos.mpr hr)
  have htail_vol :
      |Real.log (ZP / (wilsonCharCoeff β 0) ^ Λ.card) -
        (∑ n ∈ Finset.range (N + 1),
          canonicalLogCoeff (perComplexPolymerZ (spatialTorus3D L) P β Λ) n).re| ≤
        ((9 * c) * (L : ℝ) ^ 3 * (P : ℝ)) / (r ^ N * (r - 1)) :=
    le_trans htailN (div_le_div_of_nonneg_right hnum_le hden_pos.le)
  -- Divide by `P > 0` and expand `Real.log (ZP / c₀^(6 L³ P)) / P`
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  have hlog_div : Real.log (ZP / (wilsonCharCoeff β 0) ^ Λ.card) / (P : ℝ) =
      Real.log ZP / (P : ℝ) - 6 * (L : ℝ) ^ 3 * Real.log (wilsonCharCoeff β 0) := by
    rw [Real.log_div hZP_pos.ne' hc0_pow_pos.ne', Real.log_pow, hcard_R]
    field_simp [hP_pos.ne']
  have hre_div :
      ((1 / (P : ℂ)) * ∑ n ∈ Finset.range (N + 1),
        canonicalLogCoeff (perComplexPolymerZ (spatialTorus3D L) P β Λ) n).re =
      (1 / (P : ℝ)) * (∑ n ∈ Finset.range (N + 1),
        canonicalLogCoeff (perComplexPolymerZ (spatialTorus3D L) P β Λ) n).re := by
    have h1 : (1 / (P : ℂ)) = ((1 / (P : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, Complex.re_ofReal_mul]
  rw [← hlog_div, hre_div]
  have hdiff_eq :
      Real.log (ZP / (wilsonCharCoeff β 0) ^ Λ.card) / (P : ℝ) -
        (1 / (P : ℝ)) * (∑ n ∈ Finset.range (N + 1),
          canonicalLogCoeff (perComplexPolymerZ (spatialTorus3D L) P β Λ) n).re =
      (1 / (P : ℝ)) * (Real.log (ZP / (wilsonCharCoeff β 0) ^ Λ.card) -
        (∑ n ∈ Finset.range (N + 1),
          canonicalLogCoeff (perComplexPolymerZ (spatialTorus3D L) P β Λ) n).re) := by ring
  rw [hdiff_eq, abs_mul, abs_of_pos (one_div_pos.mpr hP_pos)]
  calc
    (1 / (P : ℝ)) * |Real.log (ZP / (wilsonCharCoeff β 0) ^ Λ.card) -
        (∑ n ∈ Finset.range (N + 1),
          canonicalLogCoeff (perComplexPolymerZ (spatialTorus3D L) P β Λ) n).re|
      ≤ (1 / (P : ℝ)) * (((9 * c) * (L : ℝ) ^ 3 * (P : ℝ)) / (r ^ N * (r - 1))) :=
        mul_le_mul_of_nonneg_left htail_vol (one_div_pos.mpr hP_pos).le
    _ = ((9 * c) * (L : ℝ) ^ 3) / (r ^ N * (r - 1)) := by field_simp [hP_pos.ne']

/-- Per-period Cauchy tail bound at an ARBITRARY cutoff `N : ℕ` on `spatialTorus3D L × T_P`. -/
lemma spatialTorus3D_per_period_cauchy_tail_at_cutoff (L P : ℕ) [NeZero L] [NeZero P]
    [DecidableEq (Plaq (perSrc (spatialTorus3D L) P) (perDst (spatialTorus3D L) P))]
    [DecidableRel (perPolymerIncompat (spatialTorus3D L) P)]
    {r β : ℝ} (hr : 1 < r) (hβ0 : 0 ≤ β) (hβle : β ≤ perKPBeta0 r) (N : ℕ) :
    let Λ := (Finset.univ : Finset (PerPlaq (spatialTorus3D L) P))
    let ZP := seamGaugeProjectedCyclicKernelIntegral (spatialTorus3D L) β P
    0 < ZP ∧
    |(Real.log ZP / (P : ℝ)) - 6 * (L : ℝ) ^ 3 * Real.log (wilsonCharCoeff β 0) -
      ((1 / (P : ℂ)) * ∑ n ∈ Finset.range (N + 1),
        canonicalLogCoeff (perComplexPolymerZ (spatialTorus3D L) P β Λ) n).re| ≤
      ((9 / 200 : ℝ) * (L : ℝ) ^ 3) / (r ^ N * (r - 1)) := by
  have hvol := sum_perComplexKPWeight_le_volume (spatialTorus3D_p0_injective L)
    (spatialTorus3D_site_deg_le_six L) (spatialTorus3D_edge_plaq_deg_le_four L)
    (Finset.univ : Finset (PerPlaq (spatialTorus3D L) P)) hr.le hβ0 hβle
  simpa only [show 9 * (1 / 200 : ℝ) = 9 / 200 by norm_num] using
    (spatialTorus3D_per_period_cauchy_tail_at_cutoff_of_kp L P (c := 1 / 200) hr N
      (per_complex_kp_condition (spatialTorus3D_p0_injective L)
        (spatialTorus3D_site_deg_le_six L) (spatialTorus3D_edge_plaq_deg_le_four L)
        Finset.univ hr.le hβ0 hβle)
      (by simpa only [div_eq_mul_inv, one_mul] using hvol))

private lemma spatialTorus3D_per_period_cauchy_tail_at_cutoff_wide (L P : ℕ) [NeZero L] [NeZero P]
    [DecidableEq (Plaq (perSrc (spatialTorus3D L) P) (perDst (spatialTorus3D L) P))]
    [DecidableRel (perPolymerIncompat (spatialTorus3D L) P)]
    {r β : ℝ} (hr : 1 < r) (hβ0 : 0 ≤ β) (hβle : β ≤ perKPBeta1 r) (N : ℕ) :
    let Λ := (Finset.univ : Finset (PerPlaq (spatialTorus3D L) P))
    let ZP := seamGaugeProjectedCyclicKernelIntegral (spatialTorus3D L) β P
    0 < ZP ∧
    |(Real.log ZP / (P : ℝ)) - 6 * (L : ℝ) ^ 3 * Real.log (wilsonCharCoeff β 0) -
      ((1 / (P : ℂ)) * ∑ n ∈ Finset.range (N + 1),
        canonicalLogCoeff (perComplexPolymerZ (spatialTorus3D L) P β Λ) n).re| ≤
      ((81 / 400 : ℝ) * (L : ℝ) ^ 3) / (r ^ N * (r - 1)) := by
  simpa only [show 9 * (9 / 400 : ℝ) = 81 / 400 by norm_num] using
    (spatialTorus3D_per_period_cauchy_tail_at_cutoff_of_kp L P (c := 9 / 400) hr N
      (per_complex_kp_condition_wide (spatialTorus3D_p0_injective L)
        (spatialTorus3D_site_deg_le_six L) (spatialTorus3D_edge_plaq_deg_le_four L)
        Finset.univ hr.le hβ0 hβle)
      (sum_perComplexKPWeight_le_volume_wide (spatialTorus3D_p0_injective L)
        (spatialTorus3D_site_deg_le_six L) (spatialTorus3D_edge_plaq_deg_le_four L)
        Finset.univ hr.le hβ0 hβle))

private def periodCauchyTail (L P R : ℕ) [NeZero L] [NeZero P] (r β c : ℝ) : Prop := by
  classical
  exact
    |Real.log (seamGaugeProjectedCyclicKernelIntegral (spatialTorus3D L) β P) / (P : ℝ) -
      6 * (L : ℝ) ^ 3 * Real.log (wilsonCharCoeff β 0) -
      ((1 / (P : ℂ)) * ∑ n ∈ Finset.range ((R - 2) + 1),
        canonicalLogCoeff (perComplexPolymerZ (spatialTorus3D L) P β Finset.univ) n).re| ≤
      (c * (L : ℝ) ^ 3) / (r ^ (R - 2) * (r - 1))

private theorem spatialTorus3D_per_period_pressure_diff_le_of_tail
    (L R R' : ℕ) [NeZero L] [NeZero R] [NeZero R']
    (hR3 : 3 ≤ R) (hRR' : R ≤ R')
    {r β c : ℝ}
    (htail : ∀ (P : ℕ) [NeZero P], periodCauchyTail L P R r β c) :
    |Real.log (seamGaugeProjectedCyclicKernelIntegral (spatialTorus3D L) β R) / (R : ℝ) -
      Real.log (seamGaugeProjectedCyclicKernelIntegral (spatialTorus3D L) β R') / (R' : ℝ)| ≤
      ((2 * c) * (L : ℝ) ^ 3) / (r ^ (R - 2) * (r - 1)) := by
  classical
  have h1 := htail R
  have h2 := htail R'
  unfold periodCauchyTail at h1 h2
  -- Prove the two truncated per-time Taylor sums are IDENTICAL!
  have hsum_eq :
      ((1 / (R : ℂ)) * ∑ n ∈ Finset.range ((R - 2) + 1),
        canonicalLogCoeff (perComplexPolymerZ (spatialTorus3D L) R β Finset.univ) n) =
      ((1 / (R' : ℂ)) * ∑ n ∈ Finset.range ((R - 2) + 1),
        canonicalLogCoeff (perComplexPolymerZ (spatialTorus3D L) R' β Finset.univ) n) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_le : n ≤ R - 2 := by rw [Finset.mem_range] at hn; omega
    exact per_time_canonicalLogCoeff_eq_of_ge (spatialTorus3D L)
      (spatialTorus3D_p0_injective L) β (by omega) (by omega)
  let c₀term : ℝ := 6 * (L : ℝ) ^ 3 * Real.log (wilsonCharCoeff β 0)
  let S_trunc : ℝ := ((1 / (R : ℂ)) * ∑ n ∈ Finset.range ((R - 2) + 1),
    canonicalLogCoeff (perComplexPolymerZ (spatialTorus3D L) R β Finset.univ) n).re
  have h2' : |Real.log (seamGaugeProjectedCyclicKernelIntegral (spatialTorus3D L) β R') / (R' : ℝ) -
      c₀term - S_trunc| ≤ (c * (L : ℝ) ^ 3) / (r ^ (R - 2) * (r - 1)) := by
    have hre : S_trunc = ((1 / (R' : ℂ)) * ∑ n ∈ Finset.range ((R - 2) + 1),
        canonicalLogCoeff (perComplexPolymerZ (spatialTorus3D L) R' β Finset.univ) n).re :=
      congrArg Complex.re hsum_eq
    rw [hre]
    exact h2
  have htri :
      Real.log (seamGaugeProjectedCyclicKernelIntegral (spatialTorus3D L) β R) / (R : ℝ) -
        Real.log (seamGaugeProjectedCyclicKernelIntegral (spatialTorus3D L) β R') / (R' : ℝ) =
      (Real.log (seamGaugeProjectedCyclicKernelIntegral (spatialTorus3D L) β R) / (R : ℝ) -
        c₀term - S_trunc) -
      (Real.log (seamGaugeProjectedCyclicKernelIntegral (spatialTorus3D L) β R') / (R' : ℝ) -
        c₀term - S_trunc) := by ring
  rw [htri]
  calc
    |(Real.log (seamGaugeProjectedCyclicKernelIntegral (spatialTorus3D L) β R) / (R : ℝ) -
        c₀term - S_trunc) -
      (Real.log (seamGaugeProjectedCyclicKernelIntegral (spatialTorus3D L) β R') / (R' : ℝ) -
        c₀term - S_trunc)|
      ≤ |Real.log (seamGaugeProjectedCyclicKernelIntegral (spatialTorus3D L) β R) / (R : ℝ) -
          c₀term - S_trunc| +
        |Real.log (seamGaugeProjectedCyclicKernelIntegral (spatialTorus3D L) β R') / (R' : ℝ) -
          c₀term - S_trunc| := abs_sub _ _
    _ ≤ (c * (L : ℝ) ^ 3) / (r ^ (R - 2) * (r - 1)) +
        (c * (L : ℝ) ^ 3) / (r ^ (R - 2) * (r - 1)) := add_le_add h1 h2'
    _ = ((2 * c) * (L : ℝ) ^ 3) / (r ^ (R - 2) * (r - 1)) := by ring

/-- **Two-Period Normalized Pressure Difference Bound (`3 ≤ R ≤ R'`):**
At common cutoff `N = R - 2`, the finite-order Taylor sums of `1/R * log Z_R` and `1/R' * log Z_{R'}`
cancel identically (along with `6 L³ log c₀`), leaving twice the single-period Cauchy tail bound. -/
theorem spatialTorus3D_per_period_pressure_diff_le
    (L R R' : ℕ) [NeZero L] [NeZero R] [NeZero R']
    (hR3 : 3 ≤ R) (hRR' : R ≤ R')
    {r β : ℝ} (hr : 1 < r) (hβ0 : 0 ≤ β) (hβle : β ≤ perKPBeta0 r) :
    |Real.log (seamGaugeProjectedCyclicKernelIntegral (spatialTorus3D L) β R) / (R : ℝ) -
      Real.log (seamGaugeProjectedCyclicKernelIntegral (spatialTorus3D L) β R') / (R' : ℝ)| ≤
      ((9 / 100 : ℝ) * (L : ℝ) ^ 3) / (r ^ (R - 2) * (r - 1)) := by
  classical
  simpa only [show 2 * (9 / 200 : ℝ) = 9 / 100 by norm_num] using
    (spatialTorus3D_per_period_pressure_diff_le_of_tail L R R' hR3 hRR'
      (c := 9 / 200) fun P _ => by
        simpa only [periodCauchyTail] using
          (spatialTorus3D_per_period_cauchy_tail_at_cutoff L P hr hβ0 hβle (R - 2)).2)

/-- Period pressure on the wider periodic KP window. -/
theorem spatialTorus3D_per_period_pressure_diff_le_wide
    (L R R' : ℕ) [NeZero L] [NeZero R] [NeZero R']
    (hR3 : 3 ≤ R) (hRR' : R ≤ R')
    {r β : ℝ} (hr : 1 < r) (hβ0 : 0 ≤ β) (hβle : β ≤ perKPBeta1 r) :
    |Real.log (seamGaugeProjectedCyclicKernelIntegral (spatialTorus3D L) β R) / (R : ℝ) -
      Real.log (seamGaugeProjectedCyclicKernelIntegral (spatialTorus3D L) β R') / (R' : ℝ)| ≤
      ((81 / 200 : ℝ) * (L : ℝ) ^ 3) / (r ^ (R - 2) * (r - 1)) := by
  classical
  simpa only [show 2 * (81 / 400 : ℝ) = 81 / 200 by norm_num] using
    (spatialTorus3D_per_period_pressure_diff_le_of_tail L R R' hR3 hRR'
      (c := 81 / 400) fun P _ => by
        simpa only [periodCauchyTail] using
          (spatialTorus3D_per_period_cauchy_tail_at_cutoff_wide L P hr hβ0 hβle (R - 2)).2)

private theorem spatialTorus3D_periodic_pressure_error_le_of_comparison
    (L R : ℕ) [NeZero L] [NeZero R]
    {r β c : ℝ} (hβ0 : 0 ≤ β)
    (hcmp : ∀ (P : ℕ) [NeZero P], R ≤ P →
      |Real.log (seamGaugeProjectedCyclicKernelIntegral (spatialTorus3D L) β R) / (R : ℝ) -
        Real.log (seamGaugeProjectedCyclicKernelIntegral (spatialTorus3D L) β P) / (P : ℝ)| ≤
        (c * (L : ℝ) ^ 3) / (r ^ (R - 2) * (r - 1)))
    (E : PrincipalEigenpair (spatialTorus3D L) β) :
    |Real.log (seamGaugeProjectedCyclicKernelIntegral (spatialTorus3D L) β R) / (R : ℝ) -
      Real.log E.r0| ≤
      (c * (L : ℝ) ^ 3) / (r ^ (R - 2) * (r - 1)) := by
  let a : ℝ := Real.log (seamGaugeProjectedCyclicKernelIntegral (spatialTorus3D L) β R) / (R : ℝ)
  let f : ℕ+ → ℝ := fun P =>
    Real.log (seamGaugeProjectedCyclicKernelIntegral (spatialTorus3D L) β (P : ℕ)) / ((P : ℕ) : ℝ)
  have htend : Tendsto (fun P : ℕ+ => |a - f P|) atTop (𝓝 |a - Real.log E.r0|) :=
    (tendsto_const_nhds.sub (fixed_slice_pressure_tendsto_log_r0 (spatialTorus3D L) hβ0 E)).abs
  have hev : ∀ᶠ P : ℕ+ in atTop,
      |a - f P| ≤ (c * (L : ℝ) ^ 3) / (r ^ (R - 2) * (r - 1)) := by
    rw [Filter.eventually_atTop]
    refine ⟨⟨R, NeZero.pos R⟩, fun P hP => ?_⟩
    have hRP : R ≤ (P : ℕ) := hP
    haveI : NeZero (P : ℕ) := ⟨P.ne_zero⟩
    exact hcmp (P : ℕ) hRP
  exact le_of_tendsto htend hev

/-- **MAIN THEOREM 2 (Unconditional Strong-Coupling Periodic-to-Infinite-Time Pressure Error Bound):**
Sending `R' → ∞` via `fixed_slice_pressure_tendsto_log_r0` (already on `main`) yields the
explicit fixed-volume (fixed `L ≥ 1`) finite-period-to-infinite-time pressure error bound at period `R ≥ 3`
without constructing a separate infinite-cylinder `log Z`:
  `|Real.log (seamGaugeProjectedCyclicKernelIntegral (spatialTorus3D L) β R) / R - Real.log E.r0|`
  `  ≤ ((9 / 100) * (L : ℝ) ^ 3) / (r ^ (R - 2) * (r - 1))`
for every `L ≥ 1`, `R ≥ 3`, `r > 1`, `0 ≤ β ≤ perKPBeta0 r`, and `E : PrincipalEigenpair (spatialTorus3D L) β`. -/
theorem spatialTorus3D_periodic_pressure_error_le
    (L R : ℕ) [NeZero L] [NeZero R] (hR3 : 3 ≤ R)
    {r β : ℝ} (hr : 1 < r) (hβ0 : 0 ≤ β) (hβle : β ≤ perKPBeta0 r)
    (E : PrincipalEigenpair (spatialTorus3D L) β) :
    |Real.log (seamGaugeProjectedCyclicKernelIntegral (spatialTorus3D L) β R) / (R : ℝ) -
      Real.log E.r0| ≤
      ((9 / 100 : ℝ) * (L : ℝ) ^ 3) / (r ^ (R - 2) * (r - 1)) := by
  exact spatialTorus3D_periodic_pressure_error_le_of_comparison L R hβ0
    (fun P _ hRP => spatialTorus3D_per_period_pressure_diff_le L R P hR3 hRP hr hβ0 hβle) E

/-- Infinite-time pressure on the wider periodic KP window. -/
theorem spatialTorus3D_periodic_pressure_error_le_wide
    (L R : ℕ) [NeZero L] [NeZero R] (hR3 : 3 ≤ R)
    {r β : ℝ} (hr : 1 < r) (hβ0 : 0 ≤ β) (hβle : β ≤ perKPBeta1 r)
    (E : PrincipalEigenpair (spatialTorus3D L) β) :
    |Real.log (seamGaugeProjectedCyclicKernelIntegral (spatialTorus3D L) β R) / (R : ℝ) -
      Real.log E.r0| ≤
      ((81 / 200 : ℝ) * (L : ℝ) ^ 3) / (r ^ (R - 2) * (r - 1)) := by
  exact spatialTorus3D_periodic_pressure_error_le_of_comparison L R hβ0
    (fun P _ hRP => spatialTorus3D_per_period_pressure_diff_le_wide L R P hR3 hRP hr hβ0 hβle) E

end MathIR.YM.SU2PeriodicPressureError

#print axioms MathIR.YM.SU2PeriodicPressureError.perPolymerWeight_image_shiftPerPlaq
#print axioms MathIR.YM.SU2PeriodicPressureError.canonicalLogCoeff_perComplexPolymerZ_eq_R_mul_slice0
#print axioms MathIR.YM.SU2PeriodicPressureError.per_time_canonicalLogCoeff_eq_of_ge
#print axioms MathIR.YM.SU2PeriodicPressureError.spatialTorus3D_per_period_pressure_diff_le
#print axioms MathIR.YM.SU2PeriodicPressureError.spatialTorus3D_periodic_pressure_error_le
#print axioms MathIR.YM.SU2PeriodicPressureError.spatialTorus3D_per_period_pressure_diff_le_wide
#print axioms MathIR.YM.SU2PeriodicPressureError.spatialTorus3D_periodic_pressure_error_le_wide
