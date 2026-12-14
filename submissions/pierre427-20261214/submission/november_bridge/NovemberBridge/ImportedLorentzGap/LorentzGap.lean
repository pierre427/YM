/-
  NovemberBridge/ImportedLorentzGap/LorentzGap.lean
  -------------------------------------------------
  IMPORTED: port with pin adaptations, `leanprover/lean4:v4.32.0`, against the November
  submission's public `YangMills.Wightman` (OpenAI-YM-20261104 @ c1bb5a55, this package's pin).

  provenance:
  - source repository: https://github.com/latticedefect/ym_gap
  - source revision: 8fa511155136e1e2cd129017b471cc118f84acd0
  - original path: YMGap/LorentzGap.lean
  - license: none stated upstream for `YMGap/` (the repository's `LICENSE.openai-ym` covers only
    the vendored OpenAI files). Included at the repository owner's direction (2026-12-03) and
    treated as MIT. This file is a modified version of the original; see NOTICE and the
    modification list below.
  - original author: the latticedefect/ym_gap project.
  - record: `provenance/latticedefect-ym-gap-lorentz-import-20261203.json`.
  - Declarations stay in the upstream namespace `YangMills` (extending the public specification's
    namespace, as upstream does), so that dot notation (`theory.HasMassGap`) keeps working. No name
    clashes with the pinned `yang_mills` dependency (a clash would be a redeclaration error).

  modifications (exhaustive):
  - `import YMGap.Reduction` / `import YMGap.Boost` → `import NovemberBridge.ImportedLorentzGap.Boost`.
  - dropped `lorentzInput_holds`, `spectralInput_of_reconstruction`, `jointExistenceWithGap_of_three_inputs` (wrappers over upstream `Reduction.lean`/October `ChallengeSpec` targets); docstring lines naming them reworded.
  - PROOF EDIT (one line, in `onStates_comp_translation`): `simp [add_comm]` → `rw [add_comm]; congr 1`. Upstream compiles with `maxHeartbeats = 0` (unbounded, lakefile); at our pins `simp [add_comm]` exceeds 1 600 000 heartbeats (AC-ordering loop in `Lean.Meta.acLt`, tested at 200k/400k/800k/1.6M). The residual goal `Λa + t = ↑1 t + Λa` closes by commutativity and `congr 1` (`↑(1 : ProperLorentz) t` is `t` by `rfl`). With this edit every declaration builds under the default 200 000 heartbeats, so no `maxHeartbeats` option is set.
  - this provenance header added and trailing `#print axioms` lines appended.

  what it does: under `W0`, an energy gap `Δ > 0` is a mass gap `Δ` (`hasMassGap_of_energy_gap`), and the two forms are equivalent (`hasMassGap_iff_energy_gap`), via Lorentz covariance of the diagonal energy–momentum measures (`diagonal_onStates`).

  scope: "imported_infrastructure".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").  classification: A (established mathematics: Lorentz covariance of
  the spectral measure; not a Yang–Mills obligation by itself).

  what_it_does_not_establish:
  - No mass gap is proved for any theory: this is a statement about the two forms of the gap for an abstract theory satisfying `W0`.
  - Does not touch the open decay-rate obligation of `NovemberBridge` (common rate on matched field words).
  - Does NOT verify `src/mlx2/` inference runtime code.
-/
import NovemberBridge.ImportedLorentzGap.Boost

/-!
# From the energy gap to the mass gap, by Lorentz covariance (2026-11-15)

For a theory satisfying the public Wightman axiom `W0`, an energy gap (`projection {p ≠ 0, time p < Δ} = 0`) gives
the mass gap in its mass-shell form (`projection {p ≠ 0, p² < Δ²} = 0`). This file proves it. (Upstream states it
as `LorentzInput` of `YMGap/Reduction.lean`; that wrapper is not part of this port.)

## The argument

1. The public `PoincareAction` has a homeomorphism `coordinates` onto `ProperLorentz × Spacetime` that carries the
   product to the semidirect product. So `g · T(a)` and `T(Λ a) · g` have the same coordinates and are equal, and
   with `translationCompatibility` the unitaries satisfy `U(g) U(a) = U(Λ a) U(g)`
   (`onStates_comp_translation`).
2. `U(g)` preserves norms, hence inner products (`inner_onStates`).
3. `W0.spectralRepresentation` gives the characteristic function of each diagonal measure as a matrix element of
   the translations. With 1 and 2 the characteristic function of the diagonal measure of `U(g) ψ` at `q` is that of
   `ψ` at `Λ⁻¹ q`, so by uniqueness of characteristic functions the diagonal measure of `U(g) ψ` is the image of
   that of `ψ` under the transpose of `Λ⁻¹` (`diagonal_onStates`).
4. For a boost the transpose of the inverse is the opposite boost, and every Lorentz transformation has a
   preimage under `coordinates`. So the preimage of the energy shell `{p ≠ 0, time p < Δ}` under any boost is null
   for every state (`diagonal_boost_preimage`).
5. Every nonzero momentum of the forward cone with `p² < Δ²` lies in the energy shell or in the preimage of it
   under a boost (`belowGap_forwardCone_cover`). These sets are open, so the region is locally null, hence null
   (the space is second countable). The rest of `{p ≠ 0, p² < Δ²}` is outside the forward cone, which is null by
   `W0.positiveEnergy`.

Only `W0` and the structure fields of the theory are used; `W1`, `W2`, `W3` are not.

## What is here

* `WightmanTheory.onStates_comp_translation`, `inner_onStates`, `diagonal_onStates`: covariance of the diagonal
  energy–momentum measures.
* `WightmanTheory.hasMassGap_of_energy_gap`: **under `W0`, an energy gap `Δ > 0` is a mass gap `Δ`.**
* `WightmanTheory.hasMassGap_iff_energy_gap`: under `W0` the two forms of the gap are equivalent.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory Set
open scoped InnerProductSpace

namespace WightmanTheory

variable {H : HilbertSpace} {Labels : FieldLabels} (theory : WightmanTheory H Labels)

/-- **Lorentz transformations move translations.** `U(g) U(a) = U(Λ a) U(g)`, with `Λ` the Lorentz part of `g`.
The two group elements have the same coordinates. -/
lemma onStates_comp_translation (g : theory.poincare.Symmetry) (a : Spacetime) :
    (theory.poincare.onStates g).comp (theory.translations.operator a)
      = (theory.translations.operator ((theory.poincare.coordinates g).1.val.val a)).comp
          (theory.poincare.onStates g) := by
  have hg : g * theory.poincare.pureTranslation a
      = theory.poincare.pureTranslation ((theory.poincare.coordinates g).1.val.val a) * g := by
    apply theory.poincare.coordinates.injective
    obtain ⟨h1, h2⟩ := theory.poincare.productCoordinates g (theory.poincare.pureTranslation a)
    obtain ⟨h3, h4⟩ := theory.poincare.productCoordinates
      (theory.poincare.pureTranslation ((theory.poincare.coordinates g).1.val.val a)) g
    obtain ⟨h5, h6⟩ := theory.poincare.translationCoordinates a
    obtain ⟨h7, h8⟩ := theory.poincare.translationCoordinates ((theory.poincare.coordinates g).1.val.val a)
    refine Prod.ext (Subtype.ext ?_) ?_
    · rw [h1, h3, h5, h7, mul_one, one_mul]
    · rw [h2, h4, h6, h7, h8]
      rw [add_comm]
      congr 1
  rw [← theory.translationCompatibility, ← theory.translationCompatibility, ← theory.poincare.composition,
    ← theory.poincare.composition, hg]

/-- The Poincaré unitaries preserve inner products. -/
lemma inner_onStates (g : theory.poincare.Symmetry) (φ ψ : H.carrier) :
    inner ℂ (theory.poincare.onStates g φ) (theory.poincare.onStates g ψ) = inner ℂ φ ψ :=
  (⟨(theory.poincare.onStates g).toLinearMap, theory.poincare.unitary g⟩ :
    H.carrier →ₗᵢ[ℂ] H.carrier).inner_map_map φ ψ

/-- **Covariance of the energy–momentum measure.** If `N` inverts the Lorentz part of `g` and `M` is the transpose
of `N` for the Euclidean inner product, the diagonal measure of `U(g) ψ` is the image under `M` of that of `ψ`. -/
theorem diagonal_onStates (w0 : theory.W0) (g : theory.poincare.Symmetry) (M N : Spacetime →L[ℝ] Spacetime)
    (hN : ∀ q, (theory.poincare.coordinates g).1.val.val (N q) = q)
    (hM : ∀ x q, ⟪x, N q⟫_ℝ = ⟪M x, q⟫_ℝ) (ψ : H.carrier) :
    theory.energyMomentum.diagonal (theory.poincare.onStates g ψ)
      = (theory.energyMomentum.diagonal ψ).map M := by
  apply Measure.ext_of_charFun
  funext q
  have h1 : theory.translations.operator q (theory.poincare.onStates g ψ)
      = theory.poincare.onStates g (theory.translations.operator (N q) ψ) := by
    have h := congrArg (fun T : H.Operator => T ψ) (theory.onStates_comp_translation g (N q))
    simp only [ContinuousLinearMap.comp_apply, hN] at h
    exact h.symm
  rw [w0.spectralRepresentation, h1, theory.inner_onStates, ← w0.spectralRepresentation, charFun_apply,
    charFun_apply, integral_map M.continuous.aemeasurable
      (by fun_prop : Continuous fun y : Spacetime => Complex.exp (↑⟪y, q⟫_ℝ * Complex.I)).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show Complex.exp (↑⟪x, N q⟫_ℝ * Complex.I) = Complex.exp (↑⟪M x, q⟫_ℝ * Complex.I)
  rw [hM]

/-- If no state has energy–momentum in a region, none has any in its preimage under a boost. -/
lemma diagonal_boost_preimage (w0 : theory.W0) {n : Spacetime} (hn : IsSpatialUnit n) (θ : ℝ)
    {s : Set Spacetime} (hs : MeasurableSet s) (h : ∀ ψ : H.carrier, theory.energyMomentum.diagonal ψ s = 0)
    (ψ : H.carrier) : theory.energyMomentum.diagonal ψ (lorentzBoost n θ ⁻¹' s) = 0 := by
  have hcoord : (theory.poincare.coordinates
      (theory.poincare.coordinates.symm (boostLorentz hn (-θ), 0))).1 = boostLorentz hn (-θ) := by
    rw [Homeomorph.apply_symm_apply]
  have hcov := theory.diagonal_onStates w0 (theory.poincare.coordinates.symm (boostLorentz hn (-θ), 0))
    (lorentzBoost n θ) (lorentzBoost n θ)
    (fun q => by
      rw [hcoord, boostLorentz_apply]
      exact lorentzBoost_neg_apply hn θ q)
    (fun x q => (inner_lorentzBoost_left θ x q).symm) ψ
  rw [← Measure.map_apply (lorentzBoost n θ).continuous.measurable hs, ← hcov]
  exact h _

/-- **Under `W0`, an energy gap is a mass gap.** If the energy–momentum projection of `{p ≠ 0, time p < Δ}` is
zero for some `Δ > 0`, the projection of `{p ≠ 0, p² < Δ²}` is zero. -/
theorem hasMassGap_of_energy_gap (w0 : theory.W0) {Δ : ℝ} (hΔ : 0 < Δ)
    (hE : theory.energyMomentum.projection (energyBelow Δ) = 0) : theory.HasMassGap Δ := by
  refine ⟨hΔ, ?_⟩
  have hE' : ∀ ψ : H.carrier, theory.energyMomentum.diagonal ψ (energyBelow Δ) = 0 :=
    fun ψ => theory.energyMomentum.diagonal_eq_zero (measurableSet_energyBelow Δ) hE ψ
  have hcone : MeasurableSet (belowGap Δ ∩ forwardCone) :=
    (measurableSet_belowGap Δ).inter isClosed_forwardCone.measurableSet
  have hin : theory.energyMomentum.projection (belowGap Δ ∩ forwardCone) = 0 := by
    refine theory.energyMomentum.projection_eq_zero_of_diagonal hcone fun ψ => ?_
    refine measure_null_of_locally_null _ fun p hp => ?_
    rcases belowGap_forwardCone_cover hΔ hp.1 hp.2 with h | ⟨n, hn, θ, h⟩
    · exact ⟨energyBelow Δ, mem_nhdsWithin_of_mem_nhds ((isOpen_energyBelow Δ).mem_nhds h), hE' ψ⟩
    · exact ⟨lorentzBoost n θ ⁻¹' energyBelow Δ,
        mem_nhdsWithin_of_mem_nhds
          (((isOpen_energyBelow Δ).preimage (lorentzBoost n θ).continuous).mem_nhds h),
        theory.diagonal_boost_preimage w0 hn θ (measurableSet_energyBelow Δ) hE' ψ⟩
  refine theory.energyMomentum.projection_eq_zero_of_subset_union (measurableSet_belowGap Δ)
    measurableSet_forwardCone_compl hcone (fun p hp => ?_) w0.positiveEnergy hin
  by_cases hc : p ∈ forwardCone
  · exact Or.inr ⟨hp, hc⟩
  · exact Or.inl hc

/-- Under `W0` the energy form and the mass-shell form of the gap are equivalent. -/
theorem hasMassGap_iff_energy_gap (w0 : theory.W0) {Δ : ℝ} (hΔ : 0 < Δ) :
    theory.HasMassGap Δ ↔ theory.energyMomentum.projection (energyBelow Δ) = 0 :=
  ⟨fun h => h.energy w0, theory.hasMassGap_of_energy_gap w0 hΔ⟩

end WightmanTheory

end YangMills

#print axioms YangMills.WightmanTheory.onStates_comp_translation
#print axioms YangMills.WightmanTheory.diagonal_onStates
#print axioms YangMills.WightmanTheory.hasMassGap_of_energy_gap
#print axioms YangMills.WightmanTheory.hasMassGap_iff_energy_gap
