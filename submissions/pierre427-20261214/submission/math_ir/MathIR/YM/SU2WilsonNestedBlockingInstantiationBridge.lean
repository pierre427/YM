/-
  MathIR/YM/SU2WilsonNestedBlockingInstantiationBridge.lean
  ---------------------------------------------------------
  P0 Multiscale Assembly Instantiation (2026-12-02, `seq 3909`):
  Instantiates the nested conditional-projection skeleton of
  `SU2MultiscaleSpectralAssemblyBridge` on the stationary 4D `SU(2)` Wilson
  coordinates (`SpatialConfig (spatialTorus3D L)`, stationary vacuum law
  `π = groundStateMeasure E`), with:
  - Explicit type/nesting audit of existing coarse maps (`R2ZeroModeCoordinate.zeroModeFull`,
    `SU2VacuumOverlappingBlockComparison.torusOverlappingBlock`, 4D `Balaban4DBlockSpinFiberDisintegration`),
  - Verified exact compositional 3D spatial blocking map `spatialBlockMap b L'` (ordered
    `SU(2)` product of `b` consecutive straight links per coarse edge),
  - Exact two-scale compositional factorization `spatialBlockMap_comp_eq` (`Φ₂ = Ψ₁ ∘ Φ₁`)
    and exact terminal toron / Polyakov-loop factorization `originToronTrace_spatialBlockMap`,
  - Exact nested sub-σ-fields `m_toron ≤ m₂ ≤ m₁ ≤ m₀ equal to the ambient slice σ-field` on
    `SpatialConfig (spatialTorus3D (b₁ * (b₂ * L₂)))`,
  - Common fixed-physical-time Doob dissipation
    `doobDissip E k f := l2Inner (groundStateMeasure E) f (f - (doobMarkovOp E)^[k] f)`
    with `doobDissip_nonneg`,
  - Direct instantiation of `wilson_nested_condExp_variance_pythagoras` and
    `wilson_multiscale_spectral_inequality_toron_split` on the concrete two-scale Wilson
    filtration, isolating the single first-scale increment inequality connecting
    `∫_{G₀} (f - π[f | m₁])² dπ` to `doobDissip E k f` and checked local estimates
    (`leanprover/lean4:v4.32.0`, targeted Mathlib imports only, zero `sorry`, zero `admit`,
    zero `axiom`, zero `native_decide`, zero warnings, standard axioms
    `[propext, Classical.choice, Quot.sound]` only).

  Exact Type / Nesting Audit of Existing Coarse Maps:
  1. `R2ZeroModeCoordinate.zeroModeFull n α : SpatialConfig (spatialTorus3D L) → (Fin 3 → ℝ) × (Fin 3 → ℝ)`:
     codomain is `(Fin 3 → ℝ) × (Fin 3 → ℝ)` rather than a coarser `SpatialConfig (spatialTorus3D L')`,
     and `n`-step APE smearing mixes links across all spatial plaquettes before taking Polyakov loops,
     and its factorization through a single-scale block-link decimation remains open.
  2. `SU2VacuumOverlappingBlockComparison.torusOverlappingBlock L B m`: defines overlapping edge
     subsets (`Finset (spatialTorus3D L).Edge`) and their exterior σ-field `exteriorSigma L B m s`,
     not a coarse gauge configuration on `spatialTorus3D (L / B)`.
  3. `Balaban4DBlockSpinFiberDisintegration`: lives on 4D hypercubic link configurations rather than
     the 3D spatial transfer-operator slice `SpatialConfig (spatialTorus3D L)` of `groundStateMeasure E`.
  Verified substitute for the first two physical blocking scales: `spatialBlockMap b L'` below,
  which maps `SpatialConfig (spatialTorus3D (b * L')) → SpatialConfig (spatialTorus3D L')`,
  is measurable and satisfies exact compositional nesting `Φ₂ = Ψ₁ ∘ Φ₁` as well
  as exact factorization of the three squared origin Polyakov traces `originToronTrace`.

  classification: derived_lemma (concrete two-scale Wilson blocking instantiation of the
    nested conditional-projection multiscale spectral inequality on `groundStateMeasure E`
    with fixed-physical-time Doob dissipation).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Does NOT prove the first-scale local coercivity constant `C_hard₀`, second-scale coercivity
    `C_hard₁`, terminal transverse/toron constants `C_trans, C_toron`, or summable bad-region
    error budgets `ε₀, ε₁, ε_trans, ε_toron` on the actual Wilson law.
  - Does NOT duplicate HGR, weighted IMS, or temporal comparator proofs (owned separately).
  - Keeps finite-period periodic-to-vacuum transfer and continuum dense-span matching as
    separately named hypotheses; does NOT prove the 4D Yang–Mills mass gap
    (`scope: "exploratory_research"`).
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.CanonicalTransferOperatorVacuum
import MathIR.YM.SU2MultiscaleSpectralAssemblyBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal
open MeasureTheory
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2MultiscaleSpectralAssembly

namespace MathIR.YM.SU2WilsonNestedBlockingInstantiation

noncomputable section

-- ============================================================================
-- Section 1: Exact Compositional 3D Spatial Blocking Map on `spatialTorus3D`
-- ============================================================================

/-- Shift a 3D torus site `(x, y, z)` by `k : ℕ` steps along axis `d : Fin 3`. -/
def shiftSite {L : ℕ} [NeZero L] (p : Fin L × Fin L × Fin L) (d : Fin 3) (k : ℕ) :
    Fin L × Fin L × Fin L :=
  match d with
  | ⟨0, _⟩ => (p.1 + Fin.ofNat L k, p.2.1, p.2.2)
  | ⟨1, _⟩ => (p.1, p.2.1 + Fin.ofNat L k, p.2.2)
  | ⟨2, _⟩ => (p.1, p.2.1, p.2.2 + Fin.ofNat L k)

lemma shiftSite_zero {L : ℕ} [NeZero L] (p : Fin L × Fin L × Fin L) (d : Fin 3) :
    shiftSite p d 0 = p := by
  fin_cases d <;> simp [shiftSite]

lemma fin_ofNat_add (L m n : ℕ) [NeZero L] :
    Fin.ofNat L m + Fin.ofNat L n = Fin.ofNat L (m + n) := by
  apply Fin.ext
  simp [Fin.ofNat, Fin.val_add]

lemma shiftSite_add {L : ℕ} [NeZero L] (p : Fin L × Fin L × Fin L) (d : Fin 3) (m n : ℕ) :
    shiftSite (shiftSite p d m) d n = shiftSite p d (m + n) := by
  fin_cases d <;> simp only [shiftSite, add_assoc, fin_ofNat_add]

/-- Ordered `SU(2)` product of `n` consecutive straight links along axis `d` starting at `p`. -/
def segProd {L : ℕ} [NeZero L] (U : SpatialConfig (spatialTorus3D L))
    (p : Fin L × Fin L × Fin L) (d : Fin 3) : ℕ → SU2Mat
  | 0 => 1
  | n + 1 => segProd U p d n * U (shiftSite p d n, d)

lemma segProd_add {L : ℕ} [NeZero L] (U : SpatialConfig (spatialTorus3D L))
    (p : Fin L × Fin L × Fin L) (d : Fin 3) (m n : ℕ) :
    segProd U p d (m + n) = segProd U p d m * segProd U (shiftSite p d m) d n := by
  induction n with
  | zero => simp [segProd]
  | succ n ih =>
      rw [← Nat.add_assoc, segProd, ih, segProd, mul_assoc, shiftSite_add]

lemma measurable_segProd {L : ℕ} [NeZero L] (p : Fin L × Fin L × Fin L) (d : Fin 3) (n : ℕ) :
    Measurable (fun U : SpatialConfig (spatialTorus3D L) => segProd U p d n) := by
  induction n with
  | zero =>
      simp only [segProd]
      exact measurable_const
  | succ n ih =>
      simp only [segProd]
      exact ih.mul (measurable_pi_apply (shiftSite p d n, d))

/-- Embed a coarse coordinate `x : Fin L'` into `Fin (b * L')` as `b * x`. -/
def scaleCoord (b L' : ℕ) [NeZero b] [NeZero L'] (x : Fin L') : Fin (b * L') :=
  ⟨b * x.val, Nat.mul_lt_mul_of_pos_left x.isLt (Nat.pos_of_ne_zero (NeZero.ne b))⟩

/-- Embed a coarse 3D torus site `(X, Y, Z)` into `spatialTorus3D (b * L')`. -/
def scaleSite (b L' : ℕ) [NeZero b] [NeZero L'] (P : Fin L' × Fin L' × Fin L') :
    Fin (b * L') × Fin (b * L') × Fin (b * L') :=
  (scaleCoord b L' P.1, scaleCoord b L' P.2.1, scaleCoord b L' P.2.2)

lemma scaleCoord_add_nat (b L' : ℕ) [NeZero b] [NeZero L'] (x : Fin L') (k : ℕ) :
    scaleCoord b L' (x + Fin.ofNat L' k) = scaleCoord b L' x + Fin.ofNat (b * L') (b * k) := by
  apply Fin.ext
  simp only [scaleCoord, Fin.ofNat, Fin.val_add]
  calc b * ((x.val + k % L') % L')
      = (b * (x.val + k % L')) % (b * L') := (Nat.mul_mod_mul_left b (x.val + k % L') L').symm
    _ = (b * x.val + b * (k % L')) % (b * L') := by rw [Nat.mul_add]
    _ = (b * x.val + (b * k) % (b * L')) % (b * L') := by rw [Nat.mul_mod_mul_left]

lemma shiftSite_scaleSite (b L' : ℕ) [NeZero b] [NeZero L']
    (P : Fin L' × Fin L' × Fin L') (d : Fin 3) (k : ℕ) :
    scaleSite b L' (shiftSite P d k) = shiftSite (scaleSite b L' P) d (b * k) := by
  fin_cases d <;> simp only [shiftSite, scaleSite, scaleCoord_add_nat]

/-- **Exact Compositional 3D Spatial Blocking Map:**
Maps a fine gauge configuration on `spatialTorus3D (b * L')` to a coarse gauge configuration
on `spatialTorus3D L'` by taking the ordered `SU(2)` product of `b` consecutive fine links
along each coarse edge. -/
def spatialBlockMap (b L' : ℕ) [NeZero b] [NeZero L'] :
    SpatialConfig (spatialTorus3D (b * L')) → SpatialConfig (spatialTorus3D L') :=
  fun U e => segProd U (scaleSite b L' e.1) e.2 b

lemma measurable_spatialBlockMap (b L' : ℕ) [NeZero b] [NeZero L'] :
    Measurable (spatialBlockMap b L') := by
  refine measurable_pi_lambda _ fun e => ?_
  exact measurable_segProd (scaleSite b L' e.1) e.2 b

/-- Fundamental segment-product composition lemma:
`segProd (spatialBlockMap b L' U) P d k = segProd U (scaleSite b L' P) d (b * k)`. -/
theorem segProd_spatialBlockMap (b L' : ℕ) [NeZero b] [NeZero L']
    (U : SpatialConfig (spatialTorus3D (b * L')))
    (P : Fin L' × Fin L' × Fin L') (d : Fin 3) (k : ℕ) :
    segProd (spatialBlockMap b L' U) P d k = segProd U (scaleSite b L' P) d (b * k) := by
  induction k with
  | zero => simp [segProd]
  | succ k ih =>
      rw [segProd, ih, Nat.mul_succ, segProd_add]
      congr 1
      unfold spatialBlockMap
      rw [shiftSite_scaleSite]

/-- **Exact Two-Scale Compositional Factorization (`Φ₂ = Ψ₁ ∘ Φ₁`):**
Blocking by `b₁` from `b₁ * (b₂ * L₂)` to `b₂ * L₂`, followed by blocking by `b₂` from
`b₂ * L₂` to `L₂`, equals the single direct `b₁ * b₂`-link straight-path product from
`scaleSite b₁ (b₂ * L₂) (scaleSite b₂ L₂ e.1)`. -/
theorem spatialBlockMap_comp_eq (b₁ b₂ L₂ : ℕ) [NeZero b₁] [NeZero b₂] [NeZero L₂]
    (U : SpatialConfig (spatialTorus3D (b₁ * (b₂ * L₂))))
    (e : (spatialTorus3D L₂).Edge) :
    spatialBlockMap b₂ L₂ (spatialBlockMap b₁ (b₂ * L₂) U) e =
      segProd U (scaleSite b₁ (b₂ * L₂) (scaleSite b₂ L₂ e.1)) e.2 (b₁ * b₂) := by
  unfold spatialBlockMap
  exact segProd_spatialBlockMap b₁ (b₂ * L₂) U (scaleSite b₂ L₂ e.1) e.2 b₂

/-- Straight Polyakov loop along axis `d : Fin 3` through the origin `(0, 0, 0)`. -/
def originPolyakov (L : ℕ) [NeZero L] (d : Fin 3)
    (U : SpatialConfig (spatialTorus3D L)) : SU2Mat :=
  segProd U (0, 0, 0) d L

/-- Gauge-invariant, centre-even terminal toron observable `(halfReTr P_d)²` along all 3 axes. -/
def originToronTrace (L : ℕ) [NeZero L]
    (U : SpatialConfig (spatialTorus3D L)) : Fin 3 → ℝ :=
  fun d => (halfReTr (originPolyakov L d U)) ^ 2

lemma scaleSite_zero (b L' : ℕ) [NeZero b] [NeZero L'] :
    scaleSite b L' (0, 0, 0) = (0, 0, 0) := by
  apply Prod.ext
  · apply Fin.ext; simp [scaleSite, scaleCoord]
  · apply Prod.ext
    · apply Fin.ext; simp [scaleSite, scaleCoord]
    · apply Fin.ext; simp [scaleSite, scaleCoord]

/-- **Exact Polyakov-Loop Factorization Through Spatial Blocking:**
`originPolyakov L' d (spatialBlockMap b L' U) = originPolyakov (b * L') d U`. -/
theorem originPolyakov_spatialBlockMap (b L' : ℕ) [NeZero b] [NeZero L'] (d : Fin 3)
    (U : SpatialConfig (spatialTorus3D (b * L'))) :
    originPolyakov L' d (spatialBlockMap b L' U) = originPolyakov (b * L') d U := by
  unfold originPolyakov
  rw [segProd_spatialBlockMap, scaleSite_zero]

/-- **Exact Terminal Toron Factorization Through Spatial Blocking:**
`originToronTrace L' (spatialBlockMap b L' U) = originToronTrace (b * L') U`. -/
theorem originToronTrace_spatialBlockMap (b L' : ℕ) [NeZero b] [NeZero L']
    (U : SpatialConfig (spatialTorus3D (b * L'))) :
    originToronTrace L' (spatialBlockMap b L' U) = originToronTrace (b * L') U := by
  ext d
  unfold originToronTrace
  rw [originPolyakov_spatialBlockMap]

lemma measurable_originToronTrace (L : ℕ) [NeZero L] :
    Measurable (originToronTrace L) := by
  refine measurable_pi_lambda _ fun d => ?_
  have hpoly : Measurable (originPolyakov L d) := measurable_segProd (0, 0, 0) d L
  have htr : Measurable (fun U => halfReTr (originPolyakov L d U)) :=
    continuous_halfReTr.measurable.comp hpoly
  exact htr.pow_const 2

-- ============================================================================
-- Section 2: Concrete Two-Scale Nested Sub-σ-Field Filtration on
--            `SpatialConfig (spatialTorus3D (b₁ * (b₂ * L₂)))`
-- ============================================================================

section TwoScaleFiltration

variable (b₁ b₂ L₂ : ℕ) [NeZero b₁] [NeZero b₂] [NeZero L₂]

/-- Scale-1 coarse map `Φ₁ : Cfg (b₁ * (b₂ * L₂)) → Cfg (b₂ * L₂)`. -/
def phi1 : SpatialConfig (spatialTorus3D (b₁ * (b₂ * L₂))) →
    SpatialConfig (spatialTorus3D (b₂ * L₂)) :=
  spatialBlockMap b₁ (b₂ * L₂)

/-- Scale-2 coarse map `Φ₂ = Ψ₁ ∘ Φ₁ : Cfg (b₁ * (b₂ * L₂)) → Cfg L₂`. -/
def phi2 : SpatialConfig (spatialTorus3D (b₁ * (b₂ * L₂))) →
    SpatialConfig (spatialTorus3D L₂) :=
  spatialBlockMap b₂ L₂ ∘ phi1 b₁ b₂ L₂

/-- Concrete 3-level decreasing sub-σ-field filtration (`K = 2` blocking scales):
- `twoScaleFiltration 0 = ⊤` (fine slice `b₁ * (b₂ * L₂)`),
- `twoScaleFiltration 1 = comap Φ₁` (first blocking scale `b₂ * L₂`),
- `twoScaleFiltration 2 = comap Φ₂` (second blocking scale `L₂`). -/
@[implicit_reducible]
def twoScaleFiltration :
    Fin 3 → MeasurableSpace (SpatialConfig (spatialTorus3D (b₁ * (b₂ * L₂))))
  | ⟨0, _⟩ => (inferInstance : MeasurableSpace (SpatialConfig (spatialTorus3D (b₁ * (b₂ * L₂)))))
  | ⟨1, _⟩ => MeasurableSpace.comap (phi1 b₁ b₂ L₂) inferInstance
  | ⟨2, _⟩ => MeasurableSpace.comap (phi2 b₁ b₂ L₂) inferInstance

/-- Terminal toron sub-σ-field generated by `originToronTrace`. -/
@[implicit_reducible]
def toronSigma :
    MeasurableSpace (SpatialConfig (spatialTorus3D (b₁ * (b₂ * L₂)))) :=
  MeasurableSpace.comap (originToronTrace (b₁ * (b₂ * L₂))) inferInstance

lemma twoScaleFiltration_zero :
    twoScaleFiltration b₁ b₂ L₂ 0 =
      (inferInstance : MeasurableSpace (SpatialConfig (spatialTorus3D (b₁ * (b₂ * L₂))))) :=
  rfl

lemma twoScaleFiltration_le (i : Fin 3) :
    twoScaleFiltration b₁ b₂ L₂ i ≤
      (inferInstance : MeasurableSpace (SpatialConfig (spatialTorus3D (b₁ * (b₂ * L₂))))) := by
  fin_cases i
  · exact le_rfl
  · exact (measurable_spatialBlockMap b₁ (b₂ * L₂)).comap_le
  · exact ((measurable_spatialBlockMap b₂ L₂).comp
      (measurable_spatialBlockMap b₁ (b₂ * L₂))).comap_le

/-- **Exact Nesting of Consecutive Blocking Sub-σ-Fields:**
`twoScaleFiltration k.succ ≤ twoScaleFiltration k.castSucc` for `k ∈ {0, 1}`. -/
theorem twoScaleFiltration_anti (k : Fin 2) :
    twoScaleFiltration b₁ b₂ L₂ k.succ ≤ twoScaleFiltration b₁ b₂ L₂ k.castSucc := by
  fin_cases k
  · -- `m 1 ≤ m 0 = ⊤`
    exact (measurable_spatialBlockMap b₁ (b₂ * L₂)).comap_le
  · -- `m 2 = comap (Ψ₁ ∘ Φ₁) = comap Φ₁ (comap Ψ₁ ⊤) ≤ comap Φ₁ ⊤ = m 1`
    change MeasurableSpace.comap (spatialBlockMap b₂ L₂ ∘ phi1 b₁ b₂ L₂) inferInstance ≤
      MeasurableSpace.comap (phi1 b₁ b₂ L₂) inferInstance
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_spatialBlockMap b₂ L₂).comap_le

/-- **Exact Terminal Toron Nesting (`toronSigma ≤ m 2`):**
Because `originToronTrace (b₁ * (b₂ * L₂)) = originToronTrace L₂ ∘ Φ₂`, the terminal toron
σ-field is a sub-σ-field of the coarsest blocking scale `twoScaleFiltration 2`. -/
theorem toronSigma_le_twoScaleFiltration_last :
    toronSigma b₁ b₂ L₂ ≤ twoScaleFiltration b₁ b₂ L₂ (Fin.last 2) := by
  have hfac : originToronTrace (b₁ * (b₂ * L₂)) =
      originToronTrace L₂ ∘ phi2 b₁ b₂ L₂ := by
    ext U d
    simp only [Function.comp_apply, phi2, phi1]
    rw [originToronTrace_spatialBlockMap, originToronTrace_spatialBlockMap]
  change MeasurableSpace.comap (originToronTrace (b₁ * (b₂ * L₂))) inferInstance ≤
    MeasurableSpace.comap (phi2 b₁ b₂ L₂) inferInstance
  rw [hfac, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_originToronTrace L₂).comap_le

end TwoScaleFiltration

-- ============================================================================
-- Section 3: Common Fixed-Physical-Time Doob Dissipation `doobDissip E k f`
-- ============================================================================

section DoobDissipation

variable {L : ℕ} [NeZero L] {β : ℝ}

/-- Common fixed-physical-time Doob dissipation at `k : ℕ` lattice steps
(e.g. `k = ⌈s / a⌉₊` for physical time shift `s > 0` at lattice spacing `a > 0`):
`doobDissip E k f := l2Inner (groundStateMeasure E) f (f - (doobMarkovOp E)^[k] f)`. -/
def doobDissip (E : PrincipalEigenpair (spatialTorus3D L) β) (k : ℕ)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) : ℝ :=
  l2Inner (groundStateMeasure E) f (f - (doobMarkovOp E)^[k] f)

lemma doobDissip_zero (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    doobDissip E 0 f = 0 := by
  unfold doobDissip l2Inner
  simp

/-- `L²(groundStateMeasure E)` contraction of `doobMarkovOp E`:
`l2NormSq π (doobMarkovOp E f) ≤ l2NormSq π f`. -/
lemma doobMarkovOp_l2NormSq_le (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    l2NormSq (groundStateMeasure E) (doobMarkovOp E f) ≤
      l2NormSq (groundStateMeasure E) f := by
  have h1 := doobMarkovOp_l2_contraction E f
  have hnn1 : 0 ≤ l2Norm (groundStateMeasure E) (doobMarkovOp E f) := Real.sqrt_nonneg _
  have hnn2 : 0 ≤ l2Norm (groundStateMeasure E) f := Real.sqrt_nonneg _
  have hsq : (l2Norm (groundStateMeasure E) (doobMarkovOp E f)) ^ 2 ≤
      (l2Norm (groundStateMeasure E) f) ^ 2 :=
    sq_le_sq' (by linarith) h1
  rwa [l2Norm, l2Norm, Real.sq_sqrt (l2NormSq_nonneg _ _),
    Real.sq_sqrt (l2NormSq_nonneg _ _)] at hsq

/-- `k`-step `L²(groundStateMeasure E)` contraction of `(doobMarkovOp E)^[k]`. -/
lemma doobMarkovOp_iterate_l2NormSq_le (E : PrincipalEigenpair (spatialTorus3D L) β)
    (k : ℕ) (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    l2NormSq (groundStateMeasure E) ((doobMarkovOp E)^[k] f) ≤
      l2NormSq (groundStateMeasure E) f := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (doobMarkovOp_l2NormSq_le E _).trans ih

/-- **Unconditional Nonnegativity of Fixed-Physical-Time Doob Dissipation:**
For every `k : ℕ` and every `f`, `0 ≤ doobDissip E k f`. -/
theorem doobDissip_nonneg (E : PrincipalEigenpair (spatialTorus3D L) β) (k : ℕ)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    0 ≤ doobDissip E k f := by
  let π := groundStateMeasure E
  let g := (doobMarkovOp E)^[k] f
  have hdiff_nn : 0 ≤ l2NormSq π (f - g) := l2NormSq_nonneg π (f - g)
  have hcontr : l2NormSq π g ≤ l2NormSq π f := doobMarkovOp_iterate_l2NormSq_le E k f
  have hfg_int : Integrable (fun U => f U * g U) π :=
    (f * g).integrable π
  have hff_int : Integrable (fun U => f U ^ 2) π :=
    (memLp_boundedObs (μ := π) f).integrable_sq
  have hgg_int : Integrable (fun U => g U ^ 2) π :=
    (memLp_boundedObs (μ := π) g).integrable_sq
  have hsub_int : Integrable (fun U => f U ^ 2 - 2 * (f U * g U)) π :=
    hff_int.sub (hfg_int.const_mul 2)
  have hexpand : l2NormSq π (f - g) =
      l2NormSq π f - 2 * l2Inner π f g + l2NormSq π g := by
    unfold l2NormSq l2Inner
    have hpt : (fun U => (f - g) U ^ 2) =
        fun U => (f U ^ 2 - 2 * (f U * g U)) + g U ^ 2 := by
      ext U
      change (f U - g U) ^ 2 = (f U ^ 2 - 2 * (f U * g U)) + g U ^ 2
      ring
    rw [hpt, integral_add hsub_int hgg_int,
      integral_sub hff_int (hfg_int.const_mul 2), integral_const_mul]
  have hdissip_eq : doobDissip E k f = l2NormSq π f - l2Inner π f g := by
    unfold doobDissip l2NormSq l2Inner
    have hpt : (fun U => f U * (f - g) U) = fun U => f U ^ 2 - f U * g U := by
      ext U
      change f U * (f U - g U) = f U ^ 2 - f U * g U
      ring
    rw [hpt, integral_sub hff_int hfg_int]
  linarith

end DoobDissipation

-- ============================================================================
-- Section 4: Concrete Instantiation of the Multiscale Spectral Inequality
--            on Two-Scale Wilson Blocking + Terminal Toron Split
-- ============================================================================

section ConcreteAssemblyInstantiation

variable {b₁ b₂ L₂ : ℕ} [NeZero b₁] [NeZero b₂] [NeZero L₂] {β : ℝ}

/-- **Exact Concrete Two-Scale + Toron Pythagorean Decomposition on `groundStateMeasure E`:**
For any `f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * (b₂ * L₂))))`:
`Var_π(f) = ∫ (f - Π₁ f)² dπ + ∫ (Π₁ f - Π₂ f)² dπ + ∫ (Π₂ f - Π_toron f)² dπ + ∫ (Π_toron f - E_π[f])² dπ`. -/
theorem wilson_twoScale_toron_pythagoras
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * (b₂ * L₂))) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * (b₂ * L₂))))) :
    centeredVar (groundStateMeasure E) (fun U => f U) =
      (∫ U, (f U - (groundStateMeasure E)[fun V => f V | twoScaleFiltration b₁ b₂ L₂ 1] U) ^ 2
          ∂(groundStateMeasure E)) +
      (∫ U, ((groundStateMeasure E)[fun V => f V | twoScaleFiltration b₁ b₂ L₂ 1] U -
          (groundStateMeasure E)[fun V => f V | twoScaleFiltration b₁ b₂ L₂ 2] U) ^ 2
          ∂(groundStateMeasure E)) +
      (∫ U, ((groundStateMeasure E)[fun V => f V | twoScaleFiltration b₁ b₂ L₂ 2] U -
          (groundStateMeasure E)[fun V => f V | toronSigma b₁ b₂ L₂] U) ^ 2
          ∂(groundStateMeasure E)) +
      (∫ U, ((groundStateMeasure E)[fun V => f V | toronSigma b₁ b₂ L₂] U -
          ∫ V, f V ∂(groundStateMeasure E)) ^ 2
          ∂(groundStateMeasure E)) := by
  let π := groundStateMeasure E
  have hf : MemLp (fun U => f U) 2 π := memLp_boundedObs (μ := π) f
  have hpyth := wilson_nested_condExp_variance_pythagoras E
    (twoScaleFiltration b₁ b₂ L₂)
    (twoScaleFiltration_zero b₁ b₂ L₂)
    (twoScaleFiltration_le b₁ b₂ L₂)
    (twoScaleFiltration_anti b₁ b₂ L₂) f
  have hterm := twoStep_condExp_pythagoras (μ := π)
    (toronSigma_le_twoScaleFiltration_last b₁ b₂ L₂)
    (twoScaleFiltration_le b₁ b₂ L₂ (Fin.last 2)) hf (∫ V, f V ∂π)
  haveI : SigmaFinite (π.trim (twoScaleFiltration_le b₁ b₂ L₂ 0)) :=
    (isFiniteMeasure_trim (twoScaleFiltration_le b₁ b₂ L₂ 0)).toSigmaFinite
  have hm0_eq : π[fun V => f V | twoScaleFiltration b₁ b₂ L₂ 0] = fun V => f V :=
    condExp_of_stronglyMeasurable le_rfl f.measurable'.stronglyMeasurable
      (hf.integrable one_le_two)
  rw [Fin.sum_univ_two] at hpyth
  change centeredVar π (fun U => f U) = _ at hpyth
  rw [hpyth, hterm]
  have h00 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
  have h01 : (0 : Fin 2).succ = (1 : Fin 3) := rfl
  have h10 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
  have h11 : (1 : Fin 2).succ = (2 : Fin 3) := rfl
  have hlast : Fin.last 2 = (2 : Fin 3) := rfl
  simp only [h00, h01, h10, h11, hlast, hm0_eq, π]
  ring

/-- **Single Concrete Scale-Increment Assembly on the Actual Wilson Coordinates:**
Instantiates `SU2MultiscaleSpectralAssembly.wilson_multiscale_spectral_inequality_toron_split`
on `twoScaleFiltration b₁ b₂ L₂`, `toronSigma b₁ b₂ L₂`, and common fixed-physical-time Doob
dissipation `Q = doobDissip E k f`.

Isolates the **first-scale increment inequality** `hScale0_good`:
`∫ U in G₀, (f U - π[f | Φ₁] U)² dπ ≤ C_hard₀ * doobDissip E k f`,
alongside the second-scale good coercivity (`hScale1_good`), bad-region errors (`hScale0_bad`,
`hScale1_bad`), and terminal transverse/toron estimates (`hTrans`, `hToron`).
Finite-period transfer (`periodic_to_vacuum_multiscale_transfer`) and continuum dense-span
spectral exclusion (`multiscale_dense_span_late_translate_spectral_exclusion`) remain
explicitly separate downstream hypotheses. -/
theorem wilson_twoScale_doobDissip_multiscale_inequality
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * (b₂ * L₂))) β)
    (k : ℕ)
    (G₀ G₁ : Set (SpatialConfig (spatialTorus3D (b₁ * (b₂ * L₂)))))
    (hG₀ : MeasurableSet G₀) (hG₁ : MeasurableSet G₁)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * (b₂ * L₂)))))
    {C_hard₀ C_hard₁ ε₀ ε₁ δ₀ δ₁ C_trans C_toron ε_trans ε_toron : ℝ}
    (hScale0_good :
      ∫ U in G₀, (f U -
          (groundStateMeasure E)[fun V => f V | twoScaleFiltration b₁ b₂ L₂ 1] U) ^ 2
          ∂(groundStateMeasure E) ≤
        C_hard₀ * doobDissip E k f)
    (hScale0_bad :
      ∫ U in G₀ᶜ, (f U -
          (groundStateMeasure E)[fun V => f V | twoScaleFiltration b₁ b₂ L₂ 1] U) ^ 2
          ∂(groundStateMeasure E) ≤
        ε₀ * centeredVar (groundStateMeasure E) (fun U => f U) + δ₀ * doobDissip E k f)
    (hScale1_good :
      ∫ U in G₁, ((groundStateMeasure E)[fun V => f V | twoScaleFiltration b₁ b₂ L₂ 1] U -
          (groundStateMeasure E)[fun V => f V | twoScaleFiltration b₁ b₂ L₂ 2] U) ^ 2
          ∂(groundStateMeasure E) ≤
        C_hard₁ * doobDissip E k f)
    (hScale1_bad :
      ∫ U in G₁ᶜ, ((groundStateMeasure E)[fun V => f V | twoScaleFiltration b₁ b₂ L₂ 1] U -
          (groundStateMeasure E)[fun V => f V | twoScaleFiltration b₁ b₂ L₂ 2] U) ^ 2
          ∂(groundStateMeasure E) ≤
        ε₁ * centeredVar (groundStateMeasure E) (fun U => f U) + δ₁ * doobDissip E k f)
    (hTrans :
      ∫ U, ((groundStateMeasure E)[fun V => f V | twoScaleFiltration b₁ b₂ L₂ 2] U -
          (groundStateMeasure E)[fun V => f V | toronSigma b₁ b₂ L₂] U) ^ 2
          ∂(groundStateMeasure E) ≤
        C_trans * doobDissip E k f +
          ε_trans * centeredVar (groundStateMeasure E) (fun U => f U))
    (hToron :
      ∫ U, ((groundStateMeasure E)[fun V => f V | toronSigma b₁ b₂ L₂] U -
          ∫ V, f V ∂(groundStateMeasure E)) ^ 2 ∂(groundStateMeasure E) ≤
        C_toron * doobDissip E k f +
          ε_toron * centeredVar (groundStateMeasure E) (fun U => f U))
    (hC_pos : 0 < (C_hard₀ + δ₀) + (C_hard₁ + δ₁) + (C_trans + C_toron)) :
    ((1 - ((ε₀ + ε₁) + (ε_trans + ε_toron))) /
        (((C_hard₀ + δ₀) + (C_hard₁ + δ₁)) + (C_trans + C_toron))) *
        centeredVar (groundStateMeasure E) (fun U => f U) ≤ doobDissip E k f := by
  let π := groundStateMeasure E
  have hf : MemLp (fun U => f U) 2 π := memLp_boundedObs (μ := π) f
  have hpyth := wilson_twoScale_toron_pythagoras E f
  have hint0 : Integrable (fun U =>
      (f U - π[fun V => f V | twoScaleFiltration b₁ b₂ L₂ 1] U) ^ 2) π :=
    (hf.sub (hf.condExp one_le_two)).integrable_sq
  have hint1 : Integrable (fun U =>
      (π[fun V => f V | twoScaleFiltration b₁ b₂ L₂ 1] U -
        π[fun V => f V | twoScaleFiltration b₁ b₂ L₂ 2] U) ^ 2) π :=
    ((hf.condExp one_le_two).sub (hf.condExp one_le_two)).integrable_sq
  have hsplit0 := integral_eq_good_add_bad hint0 hG₀
  have hsplit1 := integral_eq_good_add_bad hint1 hG₁
  have hmain : (1 - ((ε₀ + ε₁) + (ε_trans + ε_toron))) * centeredVar π (fun U => f U) ≤
      (((C_hard₀ + δ₀) + (C_hard₁ + δ₁)) + (C_trans + C_toron)) * doobDissip E k f := by
    nlinarith [hpyth, hsplit0, hsplit1, hScale0_good, hScale0_bad, hScale1_good, hScale1_bad,
      hTrans, hToron]
  rw [div_mul_eq_mul_div, div_le_iff₀ hC_pos]
  linarith

end ConcreteAssemblyInstantiation

#print axioms segProd_spatialBlockMap
#print axioms spatialBlockMap_comp_eq
#print axioms originPolyakov_spatialBlockMap
#print axioms originToronTrace_spatialBlockMap
#print axioms twoScaleFiltration_anti
#print axioms toronSigma_le_twoScaleFiltration_last
#print axioms doobDissip_nonneg
#print axioms wilson_twoScale_toron_pythagoras
#print axioms wilson_twoScale_doobDissip_multiscale_inequality

end

end MathIR.YM.SU2WilsonNestedBlockingInstantiation
