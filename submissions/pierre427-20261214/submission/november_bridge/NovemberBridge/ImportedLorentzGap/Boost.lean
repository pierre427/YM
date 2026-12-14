/-
  NovemberBridge/ImportedLorentzGap/Boost.lean
  --------------------------------------------
  IMPORTED: port with pin adaptations, `leanprover/lean4:v4.32.0`, against the November
  submission's public `YangMills.Wightman` (OpenAI-YM-20261104 @ c1bb5a55, this package's pin).

  provenance:
  - source repository: https://github.com/latticedefect/ym_gap
  - source revision: 8fa511155136e1e2cd129017b471cc118f84acd0
  - original path: YMGap/Boost.lean (+ `timeUnit` from YMGap/EnergyGap.lean)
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
  - `import YMGap.EnergyGap` → `import NovemberBridge.ImportedLorentzGap.MassGap`; the one declaration used from `EnergyGap.lean`, `timeUnit`, is copied verbatim at the top of the namespace.
  - this provenance header added and trailing `#print axioms` lines appended.

  what it does: Lorentz boosts as elements of the public `ProperLorentz` (`boostLorentz`), determinant one without matrices, and `belowGap_forwardCone_cover`: a nonzero forward-cone momentum with `p² < Δ²` has energy below `Δ` or is boosted there.

  scope: "imported_infrastructure".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").  classification: A (established mathematics: Lorentz covariance of
  the spectral measure; not a Yang–Mills obligation by itself).

  what_it_does_not_establish:
  - No mass gap is proved for any theory: this is a statement about the two forms of the gap for an abstract theory satisfying `W0`.
  - Does not touch the open decay-rate obligation of `NovemberBridge` (common rate on matched field words).
  - Does NOT verify `src/mlx2/` inference runtime code.
-/
import NovemberBridge.ImportedLorentzGap.MassGap

/-!
# Boosts in the public Lorentz group (2026-11-15)

The public `ProperLorentz` is the group of invertible continuous linear maps of `Spacetime` of determinant one that
preserve `minkowskiSquare` and the forward cone. This file builds the boosts as elements of it and proves the one
geometric fact the mass gap needs: a nonzero momentum of the forward cone with invariant mass below `Δ` is carried
by a boost to a momentum of energy below `Δ`.

Everything is written through the Euclidean inner product of `Spacetime`, in which time is the direction
`timeUnit`. For a unit vector `n` orthogonal to time, the boost in the plane of time and `n` with hyperbolic
parameters `(c, s)` is

  `B x = x + (c − 1)(t e₀ + a n) + s (t n + a e₀)`,  `t = time x`, `a = ⟪n, x⟫`.

## What is here

* `norm_sq_eq_time_spatial`, `minkowskiSquare_eq`, `mem_forwardCone_iff`: the public `spatial`, `minkowskiSquare`
  and `forwardCone` in terms of `time` and the Euclidean norm.
* `boostCS`, `boostCS_comp`, `inner_boostCS_left`, `minkowskiSquare_boostCS`, `boostCS_mem_forwardCone`: the boost,
  its composition law, its symmetry, and that it preserves the Minkowski square and the forward cone.
* `lorentzBoost n θ`, `lorentzBoost_comp`, `det_lorentzBoost`: the boost of rapidity `θ`; determinant one, from
  the composition law and conjugation by time reversal, with no matrix computed. (The name `boost` is taken by the
  plaquette weight of `Activity.lean`.)
* `boostLorentz`: the boost as an element of the public `ProperLorentz`.
* `belowGap_forwardCone_cover`: **a nonzero momentum of the forward cone with `p² < Δ²` either has energy below
  `Δ` or is carried there by a boost.**
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open scoped InnerProductSpace

-- PORT: `timeUnit` is copied verbatim from upstream `YMGap/EnergyGap.lean` (the only declaration of that module
-- used here), so that the time-decay part of `EnergyGap.lean` (and its `GapSupport` dependency) is not imported.
/-- The unit of time in momentum and position space. -/
def timeUnit : Spacetime := EuclideanSpace.single timeAxis (1 : ℝ)

/-! ## Time, space and the Euclidean inner product -/

lemma inner_timeUnit_left (x : Spacetime) : ⟪timeUnit, x⟫_ℝ = time x := by
  unfold timeUnit time
  rw [EuclideanSpace.inner_single_left]
  simp

lemma inner_timeUnit_right (x : Spacetime) : ⟪x, timeUnit⟫_ℝ = time x := by
  rw [real_inner_comm, inner_timeUnit_left]

lemma time_add (x y : Spacetime) : time (x + y) = time x + time y := by
  simp [time]

lemma time_sub (x y : Spacetime) : time (x - y) = time x - time y := by
  simp [time]

lemma time_smul (a : ℝ) (x : Spacetime) : time (a • x) = a * time x := by
  simp [time]

lemma time_timeUnit : time timeUnit = 1 := by
  simp [time, timeUnit]

lemma norm_sq_eq_time_spatial (x : Spacetime) : ‖x‖ ^ 2 = time x ^ 2 + ‖spatial x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  unfold time spatial
  simp [add_comm]
  rfl

/-- The Minkowski square through the energy and the Euclidean norm. -/
lemma minkowskiSquare_eq (x : Spacetime) : minkowskiSquare x = 2 * time x ^ 2 - ‖x‖ ^ 2 := by
  unfold minkowskiSquare
  rw [norm_sq_eq_time_spatial]
  ring

/-- The forward cone: nonnegative energy and nonnegative Minkowski square. -/
lemma mem_forwardCone_iff (x : Spacetime) : x ∈ forwardCone ↔ 0 ≤ time x ∧ 0 ≤ minkowskiSquare x := by
  unfold forwardCone minkowskiSquare
  constructor
  · intro h
    have h0 : 0 ≤ ‖spatial x‖ := norm_nonneg _
    exact ⟨h0.trans h, sub_nonneg.mpr (pow_le_pow_left₀ h0 h 2)⟩
  · rintro ⟨ht, hm⟩
    exact (abs_le_of_sq_le_sq' (sub_nonneg.mp hm) ht).2

/-- The part of a vector orthogonal to time has squared length `‖x‖² − t²`. -/
lemma norm_sub_time_sq (x : Spacetime) : ‖x - time x • timeUnit‖ ^ 2 = ‖x‖ ^ 2 - time x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    inner_timeUnit_left, inner_timeUnit_right, time_timeUnit]
  ring

/-! ## Unit vectors orthogonal to time -/

/-- A unit vector orthogonal to the time direction. -/
structure IsSpatialUnit (n : Spacetime) : Prop where
  norm_eq : ‖n‖ = 1
  time_eq : time n = 0

namespace IsSpatialUnit

variable {n : Spacetime}

lemma inner_self (h : IsSpatialUnit n) : ⟪n, n⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, h.norm_eq]
  norm_num

/-- The component along `n` is bounded by the spatial length. -/
lemma inner_sq_le (h : IsSpatialUnit n) (x : Spacetime) : ⟪n, x⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 - time x ^ 2 := by
  have h1 : ⟪n, x⟫_ℝ = ⟪n, x - time x • timeUnit⟫_ℝ := by
    rw [inner_sub_right, real_inner_smul_right, inner_timeUnit_right, h.time_eq]
    ring
  have h3 : |⟪n, x - time x • timeUnit⟫_ℝ| ≤ ‖n‖ * ‖x - time x • timeUnit‖ :=
    abs_real_inner_le_norm _ _
  rw [h.norm_eq, one_mul] at h3
  rw [h1, ← norm_sub_time_sq]
  exact sq_le_sq' (neg_le_of_abs_le h3) (le_of_abs_le h3)

end IsSpatialUnit

/-! ## The boost with hyperbolic parameters -/

/-- The boost in the plane of time and `n` with parameters `(c, s)`; a Lorentz transformation when `n` is a unit
vector orthogonal to time and `c² − s² = 1`. -/
def boostCS (n : Spacetime) (c s : ℝ) : Spacetime →L[ℝ] Spacetime :=
  ContinuousLinearMap.id ℝ Spacetime
    + (c - 1) • ((innerSL ℝ timeUnit).smulRight timeUnit + (innerSL ℝ n).smulRight n)
    + s • ((innerSL ℝ timeUnit).smulRight n + (innerSL ℝ n).smulRight timeUnit)

lemma boostCS_apply (n : Spacetime) (c s : ℝ) (x : Spacetime) :
    boostCS n c s x = x + (c - 1) • (time x • timeUnit + ⟪n, x⟫_ℝ • n)
      + s • (time x • n + ⟪n, x⟫_ℝ • timeUnit) := by
  simp [boostCS, inner_timeUnit_left]

lemma boostCS_one_zero (n : Spacetime) : boostCS n 1 0 = ContinuousLinearMap.id ℝ Spacetime := by
  simp [boostCS]

variable {n : Spacetime}

lemma time_boostCS (h : IsSpatialUnit n) (c s : ℝ) (x : Spacetime) :
    time (boostCS n c s x) = c * time x + s * ⟪n, x⟫_ℝ := by
  simp only [boostCS_apply, time_add, time_smul, time_timeUnit, h.time_eq]
  ring

lemma inner_boostCS (h : IsSpatialUnit n) (c s : ℝ) (x : Spacetime) :
    ⟪n, boostCS n c s x⟫_ℝ = c * ⟪n, x⟫_ℝ + s * time x := by
  simp only [boostCS_apply, inner_add_right, real_inner_smul_right, inner_timeUnit_right, h.inner_self, h.time_eq]
  ring

/-- Boosts in one plane compose by the addition law of the hyperbolic functions. -/
lemma boostCS_comp (h : IsSpatialUnit n) (c s c' s' : ℝ) :
    (boostCS n c s).comp (boostCS n c' s') = boostCS n (c * c' + s * s') (c * s' + s * c') := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [ContinuousLinearMap.comp_apply, boostCS_apply n c s, time_boostCS h, inner_boostCS h, boostCS_apply,
    boostCS_apply]
  module

/-- A boost is symmetric for the Euclidean inner product. -/
lemma inner_boostCS_left (c s : ℝ) (x y : Spacetime) :
    ⟪boostCS n c s x, y⟫_ℝ = ⟪x, boostCS n c s y⟫_ℝ := by
  have hx : ⟪x, n⟫_ℝ = ⟪n, x⟫_ℝ := real_inner_comm n x
  simp only [boostCS_apply, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_timeUnit_left, inner_timeUnit_right, hx]
  ring

lemma norm_sq_boostCS (h : IsSpatialUnit n) (c s : ℝ) (x : Spacetime) :
    ‖boostCS n c s x‖ ^ 2 = ‖x‖ ^ 2 + (c * c + s * s - 1) * (time x ^ 2 + ⟪n, x⟫_ℝ ^ 2)
      + (c * s + s * c) * (2 * time x * ⟪n, x⟫_ℝ) := by
  have hx : ⟪x, n⟫_ℝ = ⟪n, x⟫_ℝ := real_inner_comm n x
  rw [← real_inner_self_eq_norm_sq, inner_boostCS_left, ← ContinuousLinearMap.comp_apply, boostCS_comp h,
    boostCS_apply]
  simp only [inner_add_right, real_inner_smul_right, inner_timeUnit_right, real_inner_self_eq_norm_sq, hx]
  ring

/-- A boost preserves the Minkowski square. -/
lemma minkowskiSquare_boostCS (h : IsSpatialUnit n) {c s : ℝ} (hcs : c ^ 2 - s ^ 2 = 1) (x : Spacetime) :
    minkowskiSquare (boostCS n c s x) = minkowskiSquare x := by
  rw [minkowskiSquare_eq, minkowskiSquare_eq, time_boostCS h, norm_sq_boostCS h]
  linear_combination (time x ^ 2 - ⟪n, x⟫_ℝ ^ 2) * hcs

/-- A boost with `c ≥ 0` maps the forward cone into itself. -/
lemma boostCS_mem_forwardCone (h : IsSpatialUnit n) {c s : ℝ} (hc : 0 ≤ c) (hcs : c ^ 2 - s ^ 2 = 1)
    {x : Spacetime} (hx : x ∈ forwardCone) : boostCS n c s x ∈ forwardCone := by
  rw [mem_forwardCone_iff] at hx ⊢
  rw [minkowskiSquare_boostCS h hcs, time_boostCS h]
  refine ⟨?_, hx.2⟩
  have ha := h.inner_sq_le x
  have hm := hx.2
  rw [minkowskiSquare_eq] at hm
  have hat : ⟪n, x⟫_ℝ ^ 2 ≤ time x ^ 2 := by linarith
  have hs : s ^ 2 ≤ c ^ 2 := by linarith
  have hsq : (s * ⟪n, x⟫_ℝ) ^ 2 ≤ (c * time x) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul hs hat (sq_nonneg _) (sq_nonneg _)
  have hb := abs_le_of_sq_le_sq' hsq (mul_nonneg hc hx.1)
  linarith [hb.1]

/-! ## Time reversal -/

/-- Time reversal. It is not in `ProperLorentz`; it serves only to conjugate a boost into its inverse. -/
def timeFlip : Spacetime →L[ℝ] Spacetime :=
  ContinuousLinearMap.id ℝ Spacetime - (2 : ℝ) • (innerSL ℝ timeUnit).smulRight timeUnit

lemma timeFlip_apply (x : Spacetime) : timeFlip x = x - (2 * time x) • timeUnit := by
  simp [timeFlip, inner_timeUnit_left, mul_smul]

lemma time_timeFlip (x : Spacetime) : time (timeFlip x) = -time x := by
  simp only [timeFlip_apply, time_sub, time_smul, time_timeUnit]
  ring

lemma inner_timeFlip (h : IsSpatialUnit n) (x : Spacetime) : ⟪n, timeFlip x⟫_ℝ = ⟪n, x⟫_ℝ := by
  simp [timeFlip_apply, inner_sub_right, real_inner_smul_right, inner_timeUnit_right, h.time_eq]

lemma timeFlip_comp_self : timeFlip.comp timeFlip = ContinuousLinearMap.id ℝ Spacetime := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [ContinuousLinearMap.comp_apply, timeFlip_apply, time_timeFlip, timeFlip_apply,
    ContinuousLinearMap.id_apply]
  module

/-- Conjugation by time reversal inverts a boost. -/
lemma timeFlip_boostCS (h : IsSpatialUnit n) (c s : ℝ) :
    timeFlip.comp ((boostCS n c s).comp timeFlip) = boostCS n c (-s) := by
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [ContinuousLinearMap.comp_apply]
  rw [timeFlip_apply (boostCS n c s (timeFlip x)), time_boostCS h, boostCS_apply, time_timeFlip,
    inner_timeFlip h, timeFlip_apply, boostCS_apply]
  module

/-! ## The boost of rapidity `θ` -/

/-- The boost of rapidity `θ` in the plane of time and `n`. -/
def lorentzBoost (n : Spacetime) (θ : ℝ) : Spacetime →L[ℝ] Spacetime :=
  boostCS n (Real.cosh θ) (Real.sinh θ)

lemma cosh_sq_sub_sinh_sq (θ : ℝ) : Real.cosh θ ^ 2 - Real.sinh θ ^ 2 = 1 := by
  rw [Real.cosh_sq]
  ring

lemma lorentzBoost_zero (n : Spacetime) : lorentzBoost n 0 = ContinuousLinearMap.id ℝ Spacetime := by
  simp [lorentzBoost, boostCS_one_zero]

lemma lorentzBoost_comp (h : IsSpatialUnit n) (θ φ : ℝ) :
    (lorentzBoost n θ).comp (lorentzBoost n φ) = lorentzBoost n (θ + φ) := by
  unfold lorentzBoost
  rw [boostCS_comp h, Real.cosh_add, Real.sinh_add]
  congr 1
  ring

lemma lorentzBoost_neg_apply (h : IsSpatialUnit n) (θ : ℝ) (x : Spacetime) :
    lorentzBoost n (-θ) (lorentzBoost n θ x) = x := by
  rw [← ContinuousLinearMap.comp_apply, lorentzBoost_comp h, neg_add_cancel, lorentzBoost_zero,
    ContinuousLinearMap.id_apply]

lemma time_lorentzBoost (h : IsSpatialUnit n) (θ : ℝ) (x : Spacetime) :
    time (lorentzBoost n θ x) = Real.cosh θ * time x + Real.sinh θ * ⟪n, x⟫_ℝ :=
  time_boostCS h _ _ x

lemma inner_lorentzBoost_left (θ : ℝ) (x y : Spacetime) :
    ⟪lorentzBoost n θ x, y⟫_ℝ = ⟪x, lorentzBoost n θ y⟫_ℝ :=
  inner_boostCS_left _ _ x y

lemma minkowskiSquare_lorentzBoost (h : IsSpatialUnit n) (θ : ℝ) (x : Spacetime) :
    minkowskiSquare (lorentzBoost n θ x) = minkowskiSquare x :=
  minkowskiSquare_boostCS h (cosh_sq_sub_sinh_sq θ) x

lemma lorentzBoost_mem_forwardCone (h : IsSpatialUnit n) (θ : ℝ) {x : Spacetime} (hx : x ∈ forwardCone) :
    lorentzBoost n θ x ∈ forwardCone :=
  boostCS_mem_forwardCone h (Real.cosh_pos θ).le (cosh_sq_sub_sinh_sq θ) hx

lemma lorentzBoost_mem_forwardCone_iff (h : IsSpatialUnit n) (θ : ℝ) (x : Spacetime) :
    lorentzBoost n θ x ∈ forwardCone ↔ x ∈ forwardCone := by
  refine ⟨fun hx => ?_, lorentzBoost_mem_forwardCone h θ⟩
  have h1 := lorentzBoost_mem_forwardCone h (-θ) hx
  rwa [lorentzBoost_neg_apply h] at h1

/-- **A boost has determinant one.** From the composition law and conjugation by time reversal:
`det B(θ) = det B(θ/2)²`, and `det B(φ)² = det B(φ) · det B(−φ) = 1`. -/
lemma det_lorentzBoost (h : IsSpatialUnit n) (θ : ℝ) :
    LinearMap.det (lorentzBoost n θ : Spacetime →ₗ[ℝ] Spacetime) = 1 := by
  have hflip : LinearMap.det (timeFlip : Spacetime →ₗ[ℝ] Spacetime)
      * LinearMap.det (timeFlip : Spacetime →ₗ[ℝ] Spacetime) = 1 := by
    rw [← LinearMap.det_comp, ← ContinuousLinearMap.toLinearMap_comp, timeFlip_comp_self]
    simp
  have hneg : ∀ φ : ℝ, LinearMap.det (lorentzBoost n (-φ) : Spacetime →ₗ[ℝ] Spacetime)
      = LinearMap.det (lorentzBoost n φ : Spacetime →ₗ[ℝ] Spacetime) := by
    intro φ
    have hconj : lorentzBoost n (-φ) = timeFlip.comp ((lorentzBoost n φ).comp timeFlip) := by
      unfold lorentzBoost
      rw [timeFlip_boostCS h, Real.cosh_neg, Real.sinh_neg]
    rw [hconj, ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      LinearMap.det_comp]
    linear_combination (LinearMap.det (lorentzBoost n φ : Spacetime →ₗ[ℝ] Spacetime)) * hflip
  have hsq : ∀ φ : ℝ, LinearMap.det (lorentzBoost n φ : Spacetime →ₗ[ℝ] Spacetime)
      * LinearMap.det (lorentzBoost n φ : Spacetime →ₗ[ℝ] Spacetime) = 1 := by
    intro φ
    have h1 : (lorentzBoost n φ).comp (lorentzBoost n (-φ)) = ContinuousLinearMap.id ℝ Spacetime := by
      rw [lorentzBoost_comp h, add_neg_cancel, lorentzBoost_zero]
    have h2 : LinearMap.det (((lorentzBoost n φ).comp (lorentzBoost n (-φ)) : Spacetime →L[ℝ] Spacetime) :
        Spacetime →ₗ[ℝ] Spacetime) = 1 := by
      rw [h1]
      simp
    rwa [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, hneg] at h2
  have h3 : lorentzBoost n θ = (lorentzBoost n (θ / 2)).comp (lorentzBoost n (θ / 2)) := by
    rw [lorentzBoost_comp h, add_halves]
  rw [h3, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  exact hsq _

/-- The boost as a unit of the algebra of continuous linear maps. -/
def boostUnit (h : IsSpatialUnit n) (θ : ℝ) : (Spacetime →L[ℝ] Spacetime)ˣ where
  val := lorentzBoost n θ
  inv := lorentzBoost n (-θ)
  val_inv := by
    rw [ContinuousLinearMap.mul_def, lorentzBoost_comp h, add_neg_cancel, lorentzBoost_zero]
    rfl
  inv_val := by
    rw [ContinuousLinearMap.mul_def, lorentzBoost_comp h, neg_add_cancel, lorentzBoost_zero]
    rfl

/-- **The boost as an element of the public Lorentz group.** -/
def boostLorentz (h : IsSpatialUnit n) (θ : ℝ) : ProperLorentz :=
  ⟨boostUnit h θ, det_lorentzBoost h θ, fun x => minkowskiSquare_lorentzBoost h θ x,
    fun x => lorentzBoost_mem_forwardCone_iff h θ x⟩

@[simp] lemma boostLorentz_apply (h : IsSpatialUnit n) (θ : ℝ) (x : Spacetime) :
    (boostLorentz h θ).val.val x = lorentzBoost n θ x := rfl

/-! ## Reaching the energy shell -/

/-- **A momentum of mass below `Δ` is boosted to energy below `Δ`.** A nonzero momentum of the forward cone with
`p² < Δ²` either has energy below `Δ` already (when it points along time) or is carried by a boost to a momentum of
energy below `Δ`. With `t` the energy and `r` the spatial length, the boost along the spatial direction with
`e^θ = Δ/(t + r)` gives energy `(Δ + (t² − r²)/Δ)/2 < Δ`; this covers the light cone `t = r`. -/
theorem belowGap_forwardCone_cover {Δ : ℝ} (hΔ : 0 < Δ) {p : Spacetime} (hp : p ∈ belowGap Δ)
    (hc : p ∈ forwardCone) :
    p ∈ energyBelow Δ ∨
      ∃ (n : Spacetime) (_ : IsSpatialUnit n) (θ : ℝ), lorentzBoost n θ p ∈ energyBelow Δ := by
  obtain ⟨hp0, hlt⟩ := hp
  obtain ⟨ht, hm⟩ := (mem_forwardCone_iff p).mp hc
  rw [minkowskiSquare_eq] at hlt hm
  have hw2 := norm_sub_time_sq p
  by_cases hw : p - time p • timeUnit = 0
  · -- the momentum points along time
    left
    refine ⟨hp0, ?_⟩
    rw [hw, norm_zero] at hw2
    have hsq : time p ^ 2 < Δ ^ 2 := by nlinarith
    exact (abs_lt_of_sq_lt_sq' hsq hΔ.le).2
  · right
    set w : Spacetime := p - time p • timeUnit with hwdef
    set r : ℝ := ‖w‖ with hrdef
    have hr : 0 < r := norm_pos_iff.mpr hw
    have hn : IsSpatialUnit (r⁻¹ • w) := by
      refine ⟨?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ hr.ne'
      · rw [time_smul, hwdef, time_sub, time_smul, time_timeUnit]
        ring
    have ha : ⟪r⁻¹ • w, p⟫_ℝ = r := by
      have h1 : ⟪w, p⟫_ℝ = r ^ 2 := by
        rw [hw2, hwdef, inner_sub_left, real_inner_smul_left, inner_timeUnit_left,
          real_inner_self_eq_norm_sq]
        ring
      rw [real_inner_smul_left, h1]
      field_simp
    have hrt : r ≤ time p := by
      have h1 : r ^ 2 ≤ time p ^ 2 := by rw [hw2]; linarith
      exact (abs_le_of_sq_le_sq' h1 ht).2
    have hsum : 0 < time p + r := by linarith
    have hu : 0 < Δ / (time p + r) := div_pos hΔ hsum
    refine ⟨r⁻¹ • w, hn, Real.log (Δ / (time p + r)), ?_, ?_⟩
    · -- the boosted momentum is nonzero
      intro h0
      have h1 := lorentzBoost_neg_apply hn (Real.log (Δ / (time p + r))) p
      rw [h0, map_zero] at h1
      exact hp0 h1.symm
    · show time (lorentzBoost (r⁻¹ • w) (Real.log (Δ / (time p + r))) p) < Δ
      rw [time_lorentzBoost hn, ha, Real.cosh_log hu, Real.sinh_log hu, inv_div]
      have h1 : (Δ / (time p + r) + (time p + r) / Δ) / 2 * time p
          + (Δ / (time p + r) - (time p + r) / Δ) / 2 * r
            = (Δ + (time p ^ 2 - r ^ 2) / Δ) / 2 := by
        field_simp
        ring
      have h2 : (time p ^ 2 - r ^ 2) / Δ < Δ := by
        rw [div_lt_iff₀ hΔ, hw2]
        nlinarith
      rw [h1]
      linarith

end YangMills

#print axioms YangMills.det_lorentzBoost
#print axioms YangMills.boostLorentz
#print axioms YangMills.belowGap_forwardCone_cover
