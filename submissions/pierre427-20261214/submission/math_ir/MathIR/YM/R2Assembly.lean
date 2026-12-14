/-
  MathIR/YM/R2Assembly.lean
  -------------------------
  Bridge round 2, assembly of MIDDLE-Z and MIDDLE-H, 2026-12-02.
  `leanprover/lean4:v4.32.0`, Mathlib.

  Wires the concrete zero-mode coordinate of `R2ZeroModeCoordinate` into the zero-mode H2 of
  `R2ZeroModeH2` and the coupling-free assembly of `R2HardModeAssembly`, on the actual canonical
  objects (`T_norm = transferOpNorm E`, `W = centreSector E`, `μ = sliceHaar (spatialTorus3D L)`;
  Haar picture).

  * `zeroModeCoordFull n α : ZeroModeCoord L ((Fin 3 → ℝ) × (Fin 3 → ℝ))`: the full coordinate
    `zeroModeFull n α = (Z, Y)` as a `ZeroModeCoord` (measurable, gauge-invariant, centre-even).
    This replaces the scratch-concatenation check of MIDDLE-Z by a real declaration.
  * `softSpace E n α` = range of `softObs E (zeroModeCoordFull n α)` (`⊆ W`,
    `softSpace_subset_centreSector`); `hardSpace E n α = W ∩ (softSpace)⊥` in `L²(sliceHaar)`,
    i.e. the `h ∈ W` with `E_π[h/ψ₀ | σ(Z,Y)] = 0` on the bounded soft vectors.
  * `canonical_ptc_of_zeroModeFull_split`: `R2HardModeAssembly.canonical_ptc_of_split` with
    `Soft = softSpace`, `Hard = hardSpace`.  Hypotheses: the EXISTENCE of the orthogonal split
    `f = g + h` for every `f ∈ W` (explicit, not proved), `ZeroModeH2` for `zeroModeCoordFull`
    (H2-res), the restricted `⌈τ/a⌉₊`-step bound on `hardSpace` (H1-res), `θ₀ + θ₁ ≤ θ²`.
    Orthogonality of the two pieces is not a hypothesis: it follows from `hardSpace`.
  * `zeroModeFull_split_necessary`: conversely the one-step target forces both restricted bounds
    on these concrete `Soft`, `Hard` (instance of `canonical_split_necessary`).

  classification: derived_lemma; instantiation of existing abstract/canonical lemmas on the
  concrete coordinate.  Classical.  scope: "exploratory_research".  verification_level: 2
  (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - The split hypothesis: that every `f ∈ W` (bounded observable) decomposes as a bounded
    `softObs` vector plus a bounded vector orthogonal to all of them.  In `L²` this is the
    orthogonal projection onto the closure of the soft space (conditional expectation onto
    `σ(Z,Y)` in the Doob picture); its realisation inside bounded observables
    (Doob–Dynkin + boundedness of the conditional expectation) is written, not formalized.
  - H1-res and H2-res themselves at any coupling.
  - No uniformity in `a` or `L`, no continuum limit, no mass gap.
-/
import MathIR.YM.R2ZeroModeCoordinate
import MathIR.YM.R2ZeroModeH2
import MathIR.YM.R2HardModeAssembly

set_option maxHeartbeats 400000
set_option autoImplicit false

namespace MathIR.YM.R2Assembly

open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.BridgeOneFixedBoxTransfer
open MathIR.YM.BridgeOneSoftModes
open MathIR.YM.BridgeOneCentreEvenInvariance
open MathIR.YM.R2ZeroModeCoordinate
open MathIR.YM.R2ZeroModeH2
open MathIR.YM.R2HardModeAssembly

noncomputable section

variable {L : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)
local notation "μL" => sliceHaar (spatialTorus3D L)

/-- **The full zero-mode coordinate `(Z, Y)` as a `ZeroModeCoord`.** -/
def zeroModeCoordFull (L : ℕ) [NeZero L] (n : ℕ) (α : ℝ) :
    ZeroModeCoord L ((Fin 3 → ℝ) × (Fin 3 → ℝ)) where
  toFun := zeroModeFull n α
  measurable := measurable_zeroModeFull n α
  gauge_inv := zeroModeFull_gaugeInvariant n α
  centre_even := zeroModeFull_centreEven n α

/-- Soft space: the range of `softObs E (zeroModeCoordFull n α)`. -/
def softSpace (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ) :
    Set (BoundedMeasurableObs Cfg) :=
  Set.range (softObs E (zeroModeCoordFull L n α))

/-- Hard space: `W ∩ (softSpace)⊥` in `L²(sliceHaar)`. -/
def hardSpace (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ) :
    Set (BoundedMeasurableObs Cfg) :=
  {h | h ∈ centreSector E ∧ ∀ g ∈ softSpace E n α, l2Inner μL g h = 0}

theorem softSpace_subset_centreSector (E : PrincipalEigenpair (spatialTorus3D L) β)
    (n : ℕ) (α : ℝ) : softSpace E n α ⊆ centreSector E := by
  rintro _ ⟨g, rfl⟩
  exact softObs_mem_centreSector E (zeroModeCoordFull L n α) g

theorem hardSpace_subset_centreSector (E : PrincipalEigenpair (spatialTorus3D L) β)
    (n : ℕ) (α : ℝ) : hardSpace E n α ⊆ centreSector E := fun _ h => h.1

/-- **PTC and the target gap from the concrete zero-mode split.**  `canonical_ptc_of_split` with
`Soft = range (softObs E (zeroModeFull n α))` and `Hard = W ∩ Soft⊥`.  The existence of the split
(`hsplit`) is an explicit hypothesis; orthogonality is automatic. -/
theorem canonical_ptc_of_zeroModeFull_split (E : PrincipalEigenpair (spatialTorus3D L) β)
    (n : ℕ) (α : ℝ) {τ a a₀ θ θ₀ θ₁ : ℝ} (hτ : 0 < τ) (ha : 0 < a) (haa : a ≤ a₀)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθ₀ : 0 ≤ θ₀) (hθ₁ : 0 ≤ θ₁) (hsum : θ₀ + θ₁ ≤ θ ^ 2)
    (hsplit : ∀ f ∈ centreSector E,
      ∃ g ∈ softSpace E n α, ∃ h ∈ hardSpace E n α, f = g + h)
    (hH2 : ZeroModeH2 E (zeroModeCoordFull L n α) τ a θ₀)
    (hH1 : ∀ h ∈ hardSpace E n α,
      l2NormSq μL ((transferOpNorm E)^[⌈τ / a⌉₊] h) ≤ θ₁ * l2NormSq μL h) :
    ∀ f ∈ centreSector E,
      l2NormSq μL (transferOpNorm E f) ≤ (1 - (1 - θ) / (τ + a₀) * a) ^ 2 * l2NormSq μL f := by
  refine canonical_ptc_of_split E hτ ha haa hθ0 hθ1 hθ₀ hθ₁ hsum
    (softSpace E n α) (hardSpace E n α) ?_ ?_ hH1
  · intro f hf
    obtain ⟨g, hg, h, hh, rfl⟩ := hsplit f hf
    exact ⟨g, hg, h, hh, rfl, hh.2 g hg⟩
  · rintro _ ⟨g, rfl⟩
    exact hH2 g

/-- **Necessity on the concrete split.**  The one-step target `1 − c a` on `W` forces H2-res
(`ZeroModeH2` for `zeroModeCoordFull`) and H1-res on `hardSpace`, both with `e^{−2cτ}`.
Instance of `canonical_split_necessary`. -/
theorem zeroModeFull_split_necessary (E : PrincipalEigenpair (spatialTorus3D L) β)
    (n : ℕ) (α : ℝ) {τ a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hca : c * a ≤ 1)
    (h1 : ∀ f ∈ centreSector E,
      l2NormSq μL (transferOpNorm E f) ≤ (1 - c * a) ^ 2 * l2NormSq μL f) :
    ZeroModeH2 E (zeroModeCoordFull L n α) τ a (Real.exp (-(c * τ)) ^ 2) ∧
    (∀ h ∈ hardSpace E n α, l2NormSq μL ((transferOpNorm E)^[⌈τ / a⌉₊] h) ≤
        Real.exp (-(c * τ)) ^ 2 * l2NormSq μL h) := by
  obtain ⟨hS, hH⟩ := canonical_split_necessary E (τ := τ) ha hc hca (softSpace E n α)
    (hardSpace E n α) (softSpace_subset_centreSector E n α)
    (hardSpace_subset_centreSector E n α) h1
  exact ⟨fun g => hS _ ⟨g, rfl⟩, hH⟩

end

/-! ## Axiom audit -/

#print axioms zeroModeCoordFull
#print axioms softSpace_subset_centreSector
#print axioms hardSpace_subset_centreSector
#print axioms canonical_ptc_of_zeroModeFull_split
#print axioms zeroModeFull_split_necessary

end MathIR.YM.R2Assembly
