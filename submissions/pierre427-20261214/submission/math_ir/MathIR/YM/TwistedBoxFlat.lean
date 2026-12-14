/-
  MathIR/YM/TwistedBoxFlat.lean
  -----------------------------
  TWISTED-BOX lane, bridge round 2 (2026-12-02).  `leanprover/lean4:v4.32.0`, Mathlib.
  Classical vacua of the `(1,1,1)` 't Hooft-twisted spatial torus `spatialTorus3D L`.

  What is kernel-checked here:
  * Part A (pure quaternion algebra): `pure_of_anticomm` / `anticomm_of_pure` (unit
    quaternions anticommute iff both are pure and orthogonal); `quat_anticomm_triple`
    (three pairwise-anticommuting unit quaternions are simultaneously conjugate to
    `(i, j, ±k)`).
  * Part B (transport to `SU2Mat` via `su2MatMulEquivQuatSU2`): `su2_anticomm_triple`,
    `su2_anticomm_triple_classes` (exactly two simultaneous-conjugacy classes, labelled by the
    central product `ABC ∈ {−1, +1}`), `anticomm_invariant_const`.
  * Part C: `torus_commutator`, a discrete 2-torus commutator identity in any group.
  * Part D: `tHooftTwist`, `TwistedFlat`; `twistedFlat_polyakov_anticomm` (twisted flatness
    forces `P_d P_{d+1} = −P_{d+1} P_d` for the straight Polyakov loops through the origin);
    gauge and centre-flip invariance of the flat set; `polyClass_flip` (every centre flip
    exchanges the two classes); `twistEater_flat`, `twistedFlat_nonempty`;
    `twistedFlat_iff_action_max` (flat ⟺ maximiser of the twisted action);
    headline `twisted_flat_unique_mod_centre` and `twistedFlat_centreEven_holonomy_const`;
    `twistEater_adjoint_signs`.

  classification: derived_lemma.  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - The flat set is NOT proved to be a finite union of gauge orbits.  What is proved is the
    holonomy-level statement: the Polyakov triple through the origin of any twisted flat
    configuration lies in one of two simultaneous-conjugacy classes.  "A flat lattice
    connection is determined up to gauge by its holonomy" is a written argument (report §2.3).
  - Nothing quantum: no statement about near-flat configurations, the transfer operator, or
    any spectral gap.  "No classical moduli" does not imply H1.
  - The quadratic (linearised) fluctuation spectrum around the twist-eater is not formalised;
    only the adjoint sign table is (see `TwistedBoxAntiperiodicCalibration` for the 1D bound).
  - `tHooftTwist`, `twistedSpatialWilsonAction` and the plaquette sign are NOT redefined here:
    they are `TwistedBoxTransfer.tHooftTwist`, `TwistedBoxTransfer.twistedSpatialWilsonAction`
    and `TwistedBoxTransfer.twSign (spatialTorus3D L) tHooftTwist` (imported).
-/
import MathIR.YM.BridgeOneSoftModes
import MathIR.YM.CanonicalSU2WilsonMeasure
import MathIR.YM.TwistedBoxTransfer

set_option autoImplicit false

namespace MathIR.YM.TwistedBoxFlat

open Quaternion

noncomputable section

/-! ## Part A: pure quaternion algebra -/

/-- The quaternion units `i, j, k` of `ℍ[ℝ]`. -/
def qI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
def qJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
def qK : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

@[simp] lemma qI_re : qI.re = 0 := rfl
@[simp] lemma qI_imI : qI.imI = 1 := rfl
@[simp] lemma qI_imJ : qI.imJ = 0 := rfl
@[simp] lemma qI_imK : qI.imK = 0 := rfl
@[simp] lemma qJ_re : qJ.re = 0 := rfl
@[simp] lemma qJ_imI : qJ.imI = 0 := rfl
@[simp] lemma qJ_imJ : qJ.imJ = 1 := rfl
@[simp] lemma qJ_imK : qJ.imK = 0 := rfl
@[simp] lemma qK_re : qK.re = 0 := rfl
@[simp] lemma qK_imI : qK.imI = 0 := rfl
@[simp] lemma qK_imJ : qK.imJ = 0 := rfl
@[simp] lemma qK_imK : qK.imK = 1 := rfl

lemma normSq_qI : normSq qI = 1 := by rw [normSq_def']; simp
lemma normSq_qJ : normSq qJ = 1 := by rw [normSq_def']; simp
lemma normSq_qK : normSq qK = 1 := by rw [normSq_def']; simp

lemma qI_mul_qJ : qI * qJ = qK := by ext <;> simp
lemma qJ_mul_qI : qJ * qI = -qK := by ext <;> simp
lemma qJ_mul_qK : qJ * qK = qI := by ext <;> simp
lemma qK_mul_qJ : qK * qJ = -qI := by ext <;> simp
lemma qK_mul_qI : qK * qI = qJ := by ext <;> simp
lemma qI_mul_qK : qI * qK = -qJ := by ext <;> simp
lemma qI_mul_qJ_mul_qK : qI * qJ * qK = -1 := by ext <;> simp

/-- **Anticommuting unit quaternions are pure and orthogonal.**  If `a b = −b a` with
`|a| = |b| = 1`, then `Re a = Re b = 0` and `a⃗ · b⃗ = 0`. -/
theorem pure_of_anticomm (a b : ℍ[ℝ]) (ha : normSq a = 1) (hb : normSq b = 1)
    (h : a * b = -(b * a)) :
    a.re = 0 ∧ b.re = 0 ∧ a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK = 0 := by
  rw [normSq_def'] at ha hb
  have e0 := congrArg QuaternionAlgebra.re h
  have e1 := congrArg QuaternionAlgebra.imI h
  have e2 := congrArg QuaternionAlgebra.imJ h
  have e3 := congrArg QuaternionAlgebra.imK h
  simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_neg, imI_neg, imJ_neg, imK_neg] at e0 e1 e2 e3
  have hb0 : b.re = 0 := by
    linear_combination (a.re * e0 + a.imI * e1 + a.imJ * e2 + a.imK * e3) / 2 - b.re * ha
  have ha0 : a.re = 0 := by
    linear_combination (b.re * e0 + b.imI * e1 + b.imJ * e2 + b.imK * e3) / 2 - a.re * hb
  refine ⟨ha0, hb0, ?_⟩
  rw [ha0, hb0] at e0
  linear_combination -e0 / 2

/-- Conversely, pure orthogonal quaternions anticommute. -/
theorem anticomm_of_pure (a b : ℍ[ℝ]) (ha : a.re = 0) (hb : b.re = 0)
    (hd : a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK = 0) : a * b = -(b * a) := by
  ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_neg, imI_neg, imJ_neg, imK_neg,
    ha, hb] <;> first | ring1 | linear_combination (-2 : ℝ) * hd

/-- Step 1: a pure unit quaternion is conjugate to `i`: `a u = u i` with `u ≠ 0`. -/
theorem exists_conj_to_qI (a : ℍ[ℝ]) (ha : normSq a = 1) (h0 : a.re = 0) :
    ∃ u : ℍ[ℝ], u ≠ 0 ∧ a * u = u * qI := by
  rw [normSq_def', h0] at ha
  by_cases h1 : a.imI = -1
  · have hj : a.imJ = 0 := by nlinarith
    have hk : a.imK = 0 := by nlinarith
    refine ⟨qJ, fun h => by simpa using congrArg QuaternionAlgebra.imJ h, ?_⟩
    ext <;> simp [h0, h1, hj, hk]
  · refine ⟨⟨1 + a.imI, 0, -a.imK, a.imJ⟩, fun h => h1 ?_, ?_⟩
    · have := congrArg QuaternionAlgebra.re h
      simp at this; linarith
    · ext <;> simp [h0] <;> first | ring1 | linear_combination ha

/-- Step 2: a pure unit quaternion orthogonal to `i` is conjugate to `j` by an element
commuting with `i`. -/
theorem exists_conj_to_qJ (b : ℍ[ℝ]) (hb : normSq b = 1) (h0 : b.re = 0) (h1 : b.imI = 0) :
    ∃ p : ℍ[ℝ], p ≠ 0 ∧ qI * p = p * qI ∧ b * p = p * qJ := by
  rw [normSq_def', h0, h1] at hb
  by_cases h2 : b.imJ = -1
  · have hk : b.imK = 0 := by nlinarith
    refine ⟨qI, fun h => by simpa using congrArg QuaternionAlgebra.imI h, rfl, ?_⟩
    ext <;> simp [h0, h1, h2, hk]
  · refine ⟨⟨1 + b.imJ, b.imK, 0, 0⟩, fun h => h2 ?_, ?_, ?_⟩
    · have := congrArg QuaternionAlgebra.re h
      simp at this; linarith
    · ext <;> simp
    · ext <;> simp [h0, h1] <;> first | ring1 | linear_combination hb

/-- Conjugation helper: `x r = r x'`, `r ≠ 0` ⇒ `x' = r⁻¹ x r`. -/
lemma conj_eq {x x' r : ℍ[ℝ]} (hr : r ≠ 0) (h : x * r = r * x') : x' = r⁻¹ * x * r := by
  rw [mul_assoc, h, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]

lemma conj_anticomm {x y x' y' r : ℍ[ℝ]} (hr : r ≠ 0) (hx : x * r = r * x')
    (hy : y * r = r * y') (h : x * y = -(y * x)) : x' * y' = -(y' * x') := by
  rw [conj_eq hr hx, conj_eq hr hy]
  have e : ∀ u v : ℍ[ℝ], r⁻¹ * u * r * (r⁻¹ * v * r) = r⁻¹ * (u * v) * r := by
    intro u v
    simp only [mul_assoc, mul_inv_cancel_left₀ hr]
  rw [e, e, h]; noncomm_ring

lemma normSq_conj' {x r : ℍ[ℝ]} (hr : r ≠ 0) : normSq (r⁻¹ * x * r) = normSq x := by
  have : normSq r ≠ 0 := by rwa [Ne, normSq_eq_zero]
  rw [map_mul, map_mul, map_inv₀]; field_simp

/-- **Pure `SU(2)` algebra lemma (quaternion form).**  Three pairwise-anticommuting unit
quaternions are simultaneously conjugate (by a nonzero, hence after normalisation unit,
quaternion `r`) to `(i, j, k)` or to `(i, j, −k)`. -/
theorem quat_anticomm_triple (a b c : ℍ[ℝ]) (ha : normSq a = 1) (hb : normSq b = 1)
    (hc : normSq c = 1) (hab : a * b = -(b * a)) (hbc : b * c = -(c * b))
    (hca : c * a = -(a * c)) :
    ∃ r : ℍ[ℝ], r ≠ 0 ∧ a * r = r * qI ∧ b * r = r * qJ ∧
      (c * r = r * qK ∨ c * r = r * (-qK)) := by
  obtain ⟨ha0, -, -⟩ := pure_of_anticomm a b ha hb hab
  obtain ⟨u, hu0, hau⟩ := exists_conj_to_qI a ha ha0
  set b' := u⁻¹ * b * u with hb'
  have hbu : b * u = u * b' := by
    rw [hb']; simp only [← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
  have hb'n : normSq b' = 1 := by rw [hb', normSq_conj' hu0, hb]
  have hb'i : qI * b' = -(b' * qI) := conj_anticomm hu0 hau hbu hab
  obtain ⟨hre, hb're, hdot⟩ := pure_of_anticomm qI b' normSq_qI hb'n hb'i
  simp only [qI_imI, qI_imJ, qI_imK, one_mul, zero_mul, add_zero] at hdot
  obtain ⟨p, hp0, hpi, hbp⟩ := exists_conj_to_qJ b' hb'n hb're hdot
  set r := u * p with hr
  have hr0 : r ≠ 0 := mul_ne_zero hu0 hp0
  have har : a * r = r * qI := by
    rw [hr, ← mul_assoc, hau, mul_assoc, hpi, ← mul_assoc]
  have hbr : b * r = r * qJ := by
    rw [hr, ← mul_assoc, hbu, mul_assoc, hbp, ← mul_assoc]
  set c' := r⁻¹ * c * r with hc'
  have hcr : c * r = r * c' := by
    rw [hc']; simp only [← mul_assoc, mul_inv_cancel₀ hr0, one_mul]
  have hc'n : normSq c' = 1 := by rw [hc', normSq_conj' hr0, hc]
  have hac' : qI * c' = -(c' * qI) := by
    have h := conj_anticomm hr0 hcr har hca
    rw [h, neg_neg]
  have hbc' : qJ * c' = -(c' * qJ) := conj_anticomm hr0 hbr hcr hbc
  obtain ⟨-, hc're, hd1⟩ := pure_of_anticomm qI c' normSq_qI hc'n hac'
  obtain ⟨-, -, hd2⟩ := pure_of_anticomm qJ c' normSq_qJ hc'n hbc'
  simp at hd1 hd2
  have hk2 : c'.imK ^ 2 = 1 := by
    rw [normSq_def', hc're, hd1, hd2] at hc'n; linarith
  refine ⟨r, hr0, har, hbr, ?_⟩
  have hk : c'.imK = 1 ∨ c'.imK = -1 := by
    have : (c'.imK - 1) * (c'.imK + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases hk with hk | hk
  · left; rw [hcr]; congr 1; ext <;> simp [hc're, hd1, hd2, hk]
  · right; rw [hcr]; congr 1; ext <;> simp [hc're, hd1, hd2, hk]

/-! ## Part B: transport to `SU2Mat` -/

open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.BridgeOneSoftModes

local notation "zc" => su2NegOne
local notation "φ" => MathIR.YM.CanonicalSU2Wilson.su2MatMulEquivQuatSU2

lemma phi_negOne_val : (φ zc).val = -1 := by
  ext <;> simp [MathIR.YM.CanonicalSU2Wilson.su2MatMulEquivQuatSU2,
    MathIR.YM.CanonicalSU2Wilson.su2MatToQuatSU2, su2ToS3, su2NegOne]

lemma su2_eq_iff (A B : SU2Mat) : A = B ↔ (φ A).val = (φ B).val := by
  constructor
  · rintro rfl; rfl
  · intro h; exact MathIR.YM.CanonicalSU2Wilson.su2MatMulEquivQuatSU2.injective (MathIR.YM.SU2PhysicalWilson.SU2.ext h)

lemma phi_mul_val (A B : SU2Mat) : (φ (A * B)).val = (φ A).val * (φ B).val := by
  rw [map_mul]; rfl

/-- The `SU2Mat` images of the quaternion units: `sI, sJ, sK` (the elements `iσ`-type
generators of the Pauli group, up to the fixed identification `su2MatMulEquivQuatSU2`). -/
def sI : SU2Mat := MathIR.YM.CanonicalSU2Wilson.su2MatMulEquivQuatSU2.symm ⟨qI, normSq_qI⟩
def sJ : SU2Mat := MathIR.YM.CanonicalSU2Wilson.su2MatMulEquivQuatSU2.symm ⟨qJ, normSq_qJ⟩
def sK : SU2Mat := MathIR.YM.CanonicalSU2Wilson.su2MatMulEquivQuatSU2.symm ⟨qK, normSq_qK⟩

@[simp] lemma phi_sI : (φ sI).val = qI := by simp [sI]
@[simp] lemma phi_sJ : (φ sJ).val = qJ := by simp [sJ]
@[simp] lemma phi_sK : (φ sK).val = qK := by simp [sK]

lemma su2NegOne_ne_one : (zc : SU2Mat) ≠ 1 := by
  intro h
  have := congrArg (fun X => (φ X).val.re) h
  simp only [phi_negOne_val, map_one] at this
  have h1 : ((1 : MathIR.YM.SU2PhysicalWilson.SU2).val).re = 1 := rfl
  rw [h1] at this; simp at this; linarith

lemma sI_sJ_anticomm : sI * sJ = zc * (sJ * sI) := by
  rw [su2_eq_iff]; simp only [phi_mul_val, phi_sI, phi_sJ, phi_negOne_val]
  rw [qI_mul_qJ, qJ_mul_qI]; simp
lemma sJ_sK_anticomm : sJ * sK = zc * (sK * sJ) := by
  rw [su2_eq_iff]; simp only [phi_mul_val, phi_sK, phi_sJ, phi_negOne_val]
  rw [qJ_mul_qK, qK_mul_qJ]; simp
lemma sK_sI_anticomm : sK * sI = zc * (sI * sK) := by
  rw [su2_eq_iff]; simp only [phi_mul_val, phi_sK, phi_sI, phi_negOne_val]
  rw [qK_mul_qI, qI_mul_qK]; simp

lemma sI_sJ_sK : sI * sJ * sK = zc := by
  rw [su2_eq_iff]; simp only [phi_mul_val, phi_sK, phi_sI, phi_sJ, phi_negOne_val]
  exact qI_mul_qJ_mul_qK

lemma anticomm_val {A B : SU2Mat} (h : A * B = zc * (B * A)) :
    (φ A).val * (φ B).val = -((φ B).val * (φ A).val) := by
  have := congrArg (fun X => (φ X).val) h
  simp only [phi_mul_val, phi_negOne_val] at this
  rw [this]; simp

/-- **Pure `SU(2)` algebra lemma.**  Three pairwise-anticommuting elements of `SU(2)`
(`AB = −BA`, `BC = −CB`, `CA = −AC`) are simultaneously conjugate to `(sI, sJ, sK)` or to
`(sI, sJ, −sK)`. -/
theorem su2_anticomm_triple (A B C : SU2Mat) (hAB : A * B = zc * (B * A))
    (hBC : B * C = zc * (C * B)) (hCA : C * A = zc * (A * C)) :
    ∃ g : SU2Mat, A * g = g * sI ∧ B * g = g * sJ ∧ (C * g = g * sK ∨ C * g = g * (zc * sK)) := by
  obtain ⟨r, hr0, har, hbr, hcr⟩ := quat_anticomm_triple (φ A).val (φ B).val (φ C).val
    (φ A).normSq_eq_one (φ B).normSq_eq_one (φ C).normSq_eq_one
    (anticomm_val hAB) (anticomm_val hBC) (anticomm_val hCA)
  have hN : 0 < normSq r := by
    rcases (normSq_nonneg (a := r)).lt_or_eq with h | h
    · exact h
    · exact absurd (normSq_eq_zero.mp h.symm) hr0
  set s : ℝ := (Real.sqrt (normSq r))⁻¹ with hs
  set u : ℍ[ℝ] := (s : ℍ[ℝ]) * r with hu
  have hun : normSq u = 1 := by
    rw [hu, map_mul, normSq_coe, hs, inv_pow, Real.sq_sqrt hN.le, inv_mul_cancel₀ hN.ne']
  have key : ∀ x y : ℍ[ℝ], x * r = r * y → x * u = u * y := by
    intro x y h
    rw [hu, ← mul_assoc, ← coe_commutes, mul_assoc, h, ← mul_assoc]
  refine ⟨MathIR.YM.CanonicalSU2Wilson.su2MatMulEquivQuatSU2.symm ⟨u, hun⟩, ?_, ?_, ?_⟩
  · rw [su2_eq_iff, phi_mul_val, phi_mul_val, MulEquiv.apply_symm_apply, phi_sI]
    exact key _ _ har
  · rw [su2_eq_iff, phi_mul_val, phi_mul_val, MulEquiv.apply_symm_apply, phi_sJ]
    exact key _ _ hbr
  · rcases hcr with h | h
    · left
      rw [su2_eq_iff, phi_mul_val, phi_mul_val, MulEquiv.apply_symm_apply, phi_sK]
      exact key _ _ h
    · right
      rw [su2_eq_iff, phi_mul_val, phi_mul_val, MulEquiv.apply_symm_apply, phi_mul_val,
        phi_negOne_val, phi_sK]
      have := key _ _ h
      rw [this]; simp

lemma conj_of_mul_eq {A g X : SU2Mat} (h : A * g = g * X) : g⁻¹ * A * g = X := by
  rw [mul_assoc, h, ← mul_assoc, inv_mul_cancel, one_mul]

/-- **The two simultaneous-conjugacy classes**, distinguished by the central product
`ABC ∈ {−1, +1}`. -/
theorem su2_anticomm_triple_classes (A B C : SU2Mat) (hAB : A * B = zc * (B * A))
    (hBC : B * C = zc * (C * B)) (hCA : C * A = zc * (A * C)) :
    (A * B * C = zc ∧ ∃ g : SU2Mat, g⁻¹ * A * g = sI ∧ g⁻¹ * B * g = sJ ∧ g⁻¹ * C * g = sK) ∨
    (A * B * C = 1 ∧ ∃ g : SU2Mat, g⁻¹ * A * g = sI ∧ g⁻¹ * B * g = sJ ∧
      g⁻¹ * C * g = zc * sK) := by
  obtain ⟨g, hA, hB, hC⟩ := su2_anticomm_triple A B C hAB hBC hCA
  have hABg : A * B * g = g * (sI * sJ) := by
    rw [mul_assoc, hB, ← mul_assoc, hA, mul_assoc]
  rcases hC with hC | hC
  · left
    refine ⟨?_, g, conj_of_mul_eq hA, conj_of_mul_eq hB, conj_of_mul_eq hC⟩
    have : A * B * C * g = zc * g := by
      calc A * B * C * g = A * B * g * sK := by rw [mul_assoc, hC, ← mul_assoc]
        _ = g * (sI * sJ * sK) := by rw [hABg]; simp only [mul_assoc]
        _ = zc * g := by rw [sI_sJ_sK, su2NegOne_mul_comm]
    exact mul_right_cancel this
  · right
    refine ⟨?_, g, conj_of_mul_eq hA, conj_of_mul_eq hB, conj_of_mul_eq hC⟩
    have : A * B * C * g = 1 * g := by
      calc A * B * C * g = A * B * g * (zc * sK) := by rw [mul_assoc, hC, ← mul_assoc]
        _ = g * (zc * (sI * sJ * sK)) := by
            rw [hABg]; simp only [mul_assoc]
            rw [← mul_assoc sJ zc sK, ← su2NegOne_mul_comm sJ, mul_assoc zc sJ sK,
              ← mul_assoc sI zc, ← su2NegOne_mul_comm sI, mul_assoc zc sI]
        _ = 1 * g := by rw [sI_sJ_sK, negOne_mul_negOne, mul_one, one_mul]
    exact mul_right_cancel this

lemma prod_conj (g A B C : SU2Mat) :
    g⁻¹ * (A * B * C) * g = (g⁻¹ * A * g) * (g⁻¹ * B * g) * (g⁻¹ * C * g) := by group

lemma eq_of_conj_central {g X Z : SU2Mat} (hZ : ∀ Y, Z * Y = Y * Z) (h : g⁻¹ * X * g = Z) :
    X = Z := by
  have : X = g * Z * g⁻¹ := by rw [← h]; group
  rw [this, ← hZ, mul_assoc, mul_inv_cancel, mul_one]

/-- **The two classes are disjoint.**  No triple is simultaneously conjugate both to
`(sI, sJ, sK)` and to `(sI, sJ, −sK)`. -/
theorem su2_anticomm_triple_classes_exclusive (A B C : SU2Mat) :
    ¬ ((∃ g : SU2Mat, g⁻¹ * A * g = sI ∧ g⁻¹ * B * g = sJ ∧ g⁻¹ * C * g = sK) ∧
      (∃ h : SU2Mat, h⁻¹ * A * h = sI ∧ h⁻¹ * B * h = sJ ∧ h⁻¹ * C * h = zc * sK)) := by
  rintro ⟨⟨g, h1, h2, h3⟩, ⟨h, k1, k2, k3⟩⟩
  have e1 : A * B * C = zc := by
    refine eq_of_conj_central (g := g) su2NegOne_mul_comm ?_
    rw [prod_conj, h1, h2, h3, sI_sJ_sK]
  have e2 : A * B * C = 1 := by
    refine eq_of_conj_central (g := h) (fun Y => by simp) ?_
    rw [prod_conj, k1, k2, k3, ← mul_assoc, ← su2NegOne_mul_comm (sI * sJ), mul_assoc,
      sI_sJ_sK, negOne_mul_negOne]
  exact su2NegOne_ne_one (e1.symm.trans e2)

/-- **Centre-even conjugation invariants are constant on anticommuting triples.**  Any
`Φ` invariant under simultaneous conjugation and under `C ↦ −C` takes the single value
`Φ(sI, sJ, sK)` on every pairwise-anticommuting triple. -/
theorem anticomm_invariant_const (Φ : SU2Mat → SU2Mat → SU2Mat → ℝ)
    (hconj : ∀ g x y w : SU2Mat, Φ (g⁻¹ * x * g) (g⁻¹ * y * g) (g⁻¹ * w * g) = Φ x y w)
    (hflip : ∀ x y w : SU2Mat, Φ x y (zc * w) = Φ x y w)
    (A B C : SU2Mat) (hAB : A * B = zc * (B * A))
    (hBC : B * C = zc * (C * B)) (hCA : C * A = zc * (A * C)) :
    Φ A B C = Φ sI sJ sK := by
  rcases su2_anticomm_triple_classes A B C hAB hBC hCA with ⟨-, g, h1, h2, h3⟩ | ⟨-, g, h1, h2, h3⟩
  · rw [← hconj g, h1, h2, h3]
  · rw [← hconj g, h1, h2, h3, hflip]


/-! ## Part C: a group-theoretic 2D telescoping identity -/

section Telescope

variable {G : Type*} [Group G]

/-- Ordered prefix product `f 0 * f 1 * ⋯ * f (k-1)`. -/
def pre (f : ℕ → G) (k : ℕ) : G := ((List.range k).map f).prod

@[simp] lemma pre_zero (f : ℕ → G) : pre f 0 = 1 := by simp [pre]

lemma pre_succ (f : ℕ → G) (k : ℕ) : pre f (k + 1) = pre f k * f k := by
  simp [pre, List.range_succ, List.prod_append]

lemma pre_central (c : ℕ → G) (hc : ∀ i x, c i * x = x * c i) :
    ∀ k x, pre c k * x = x * pre c k := by
  intro k
  induction k with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    rw [pre_succ, mul_assoc, hc, ← mul_assoc, ih, mul_assoc]

lemma pre_single (f : ℕ → G) :
    ∀ k, 1 ≤ k → (∀ i, 0 < i → i < k → f i = 1) → pre f k = f 0 := by
  intro k hk h
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [pre_succ]
    · rw [pre_succ, ih hk0 (fun i hi hik => h i hi (by omega)), h k hk0 (by omega), mul_one]

/-- Row telescoping: `(∏_{i<k} A i) B k = (∏_{i<k} c i) B 0 (∏_{i<k} A' i)` when every
square closes up to the central factor `c i`. -/
theorem row_telescope (A A' B c : ℕ → G) (hc : ∀ i x, c i * x = x * c i)
    (h : ∀ i, A i * B (i + 1) = c i * (B i * A' i)) :
    ∀ k, pre A k * B k = pre c k * (B 0 * pre A' k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hpc := pre_central c hc k
    calc pre A (k + 1) * B (k + 1) = pre A k * (A k * B (k + 1)) := by
          rw [pre_succ, mul_assoc]
      _ = pre A k * (c k * (B k * A' k)) := by rw [h]
      _ = c k * (pre A k * B k) * A' k := by
          rw [← mul_assoc, ← hc k (pre A k), mul_assoc, mul_assoc, mul_assoc]
      _ = c k * (pre c k * (B 0 * pre A' k)) * A' k := by rw [ih]
      _ = pre c (k + 1) * (B 0 * pre A' (k + 1)) := by
          rw [pre_succ, pre_succ, ← mul_assoc, ← hpc (c k)]; simp only [mul_assoc]

/-- **Discrete 2-torus commutator identity.**  `A i j` (horizontal) and `B i j` (vertical)
group elements on an `n × n` periodic grid with every plaquette closing up to a central
factor `c i j`: the two winding products through the origin commute up to the product of
all plaquette factors. -/
theorem torus_commutator (A B c : ℕ → ℕ → G) (hc : ∀ i j x, c i j * x = x * c i j)
    (h : ∀ i j, A i j * B (i + 1) j = c i j * (B i j * A i (j + 1)))
    (n : ℕ) (hB : ∀ j, B n j = B 0 j) (hA : ∀ i, A i n = A i 0) :
    pre (fun i => A i 0) n * pre (fun j => B 0 j) n =
      pre (fun j => pre (fun i => c i j) n) n *
        (pre (fun j => B 0 j) n * pre (fun i => A i 0) n) := by
  set R : ℕ → G := fun j => pre (fun i => A i j) n with hR
  set ρ : ℕ → G := fun j => pre (fun i => c i j) n with hρ
  have hρc : ∀ j x, ρ j * x = x * ρ j := fun j x =>
    pre_central (fun i => c i j) (fun i y => hc i j y) n x
  have hrow : ∀ j, R j * B 0 j = ρ j * (B 0 j * R (j + 1)) := by
    intro j
    have := row_telescope (fun i => A i j) (fun i => A i (j + 1)) (fun i => B i j)
      (fun i => c i j) (fun i x => hc i j x) (fun i => h i j) n
    simp only [hB j] at this
    exact this
  have hcol : ∀ k, R 0 * pre (fun j => B 0 j) k =
      pre ρ k * (pre (fun j => B 0 j) k * R k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hpc := pre_central ρ hρc k
      calc R 0 * pre (fun j => B 0 j) (k + 1)
          = pre ρ k * pre (fun j => B 0 j) k * (R k * B 0 k) := by
            rw [pre_succ, ← mul_assoc, ih]; simp only [mul_assoc]
        _ = pre ρ k * pre (fun j => B 0 j) k * (ρ k * (B 0 k * R (k + 1))) := by rw [hrow]
        _ = pre ρ k * (pre (fun j => B 0 j) k * (ρ k * (B 0 k * R (k + 1)))) := by
            rw [mul_assoc]
        _ = pre ρ k * (ρ k * (pre (fun j => B 0 j) k * (B 0 k * R (k + 1)))) := by
            rw [← mul_assoc (pre (fun j => B 0 j) k), ← hρc k (pre (fun j => B 0 j) k),
              mul_assoc]
        _ = pre ρ (k + 1) * (pre (fun j => B 0 j) (k + 1) * R (k + 1)) := by
            rw [pre_succ, pre_succ]; simp only [mul_assoc]
  have hRn : R n = R 0 := by simp only [hR, hA]
  have := hcol n
  rw [hRn] at this
  exact this

end Telescope

/-! ## Part D: twisted flat configurations on `spatialTorus3D L` -/

section Lattice

open Fin.NatCast
open MathIR.YM.TwistedBoxTransfer (tHooftTwist twistedSpatialWilsonAction signedSpatialAction)

variable {L : ℕ} [NeZero L]

/- The `(1,1,1)` twist `tHooftTwist` (plaquettes with `x_d = x_{d+1} = 0` in plane `(d, d+1)`)
and its `DecidablePred` instance are imported from `TwistedBoxTransfer`. -/

/-- The prescribed flat holonomy: `−1` on twisted plaquettes, `1` elsewhere. -/
def twistElt (p : (spatialTorus3D L).Plaq) : SU2Mat := if tHooftTwist p then zc else 1

/-- **Twisted flat configuration**: every plaquette holonomy equals its twist element. -/
def TwistedFlat (U : SpatialConfig (spatialTorus3D L)) : Prop :=
  ∀ p, CanonicalTransferOperatorVacuum.plaqHolonomy (spatialTorus3D L) U p = twistElt p

lemma twistElt_central (p : (spatialTorus3D L).Plaq) (x : SU2Mat) :
    twistElt p * x = x * twistElt p := by
  unfold twistElt; split_ifs
  · exact su2NegOne_mul_comm x
  · simp

/-- The site with `x_d = i`, `x_{d+1} = j`, third coordinate `0`. -/
def planeSite (d : Fin 3) (i j : Fin L) : Fin L × Fin L × Fin L :=
  match d with
  | ⟨0, _⟩ => (i, j, 0)
  | ⟨1, _⟩ => (0, i, j)
  | ⟨2, _⟩ => (j, 0, i)

lemma p0_plane (d : Fin 3) (i j : Fin L) :
    (spatialTorus3D L).p0 ((planeSite d i j, d) : (spatialTorus3D L).Plaq) =
      ((planeSite d i j, d) : (spatialTorus3D L).Edge) := by
  fin_cases d <;> rfl
lemma p1_plane (d : Fin 3) (i j : Fin L) :
    (spatialTorus3D L).p1 ((planeSite d i j, d) : (spatialTorus3D L).Plaq) =
      ((planeSite d (i + 1) j, d + 1) : (spatialTorus3D L).Edge) := by
  fin_cases d <;> rfl
lemma p2_plane (d : Fin 3) (i j : Fin L) :
    (spatialTorus3D L).p2 ((planeSite d i j, d) : (spatialTorus3D L).Plaq) =
      ((planeSite d i (j + 1), d) : (spatialTorus3D L).Edge) := by
  fin_cases d <;> rfl
lemma p3_plane (d : Fin 3) (i j : Fin L) :
    (spatialTorus3D L).p3 ((planeSite d i j, d) : (spatialTorus3D L).Plaq) =
      ((planeSite d i j, d + 1) : (spatialTorus3D L).Edge) := by
  fin_cases d <;> rfl

lemma coord_planeSite_d (d : Fin 3) (i j : Fin L) : coord (planeSite d i j) d = i := by
  fin_cases d <;> rfl
lemma coord_planeSite_e (d : Fin 3) (i j : Fin L) : coord (planeSite d i j) (d + 1) = j := by
  fin_cases d <;> rfl

lemma linePt_planeSite_d (d : Fin 3) (k : Fin L) : linePt d k 0 0 = planeSite d k 0 := by
  fin_cases d <;> rfl
lemma linePt_planeSite_e (d : Fin 3) (k : Fin L) : linePt (d + 1) k 0 0 = planeSite d 0 k := by
  fin_cases d <;> rfl

lemma map_finRange_eq_range {α : Type*} (f : Fin L → α) :
    (List.finRange L).map f = (List.range L).map (fun i : ℕ => f (i : Fin L)) := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_map, List.getElem_finRange]
    congr 1
    apply Fin.ext
    simp only [List.length_map, List.length_finRange] at h1
    simp [Fin.val_natCast, Nat.mod_eq_of_lt h1]

lemma natCast_fin_eq_zero_iff {i : ℕ} (hi : i < L) : ((i : Fin L) = 0) ↔ i = 0 := by
  constructor
  · intro h
    have := congrArg Fin.val h
    simpa [Fin.val_natCast, Nat.mod_eq_of_lt hi] using this
  · rintro rfl; simp

/-- **Twisted flatness forces anticommuting Polyakov loops.**  For a twisted flat
configuration, the two straight winding lines through the origin in the plane `(d, d+1)`
anticommute: `P_d P_{d+1} = −P_{d+1} P_d`. -/
theorem twistedFlat_polyakov_anticomm (U : SpatialConfig (spatialTorus3D L))
    (hU : TwistedFlat U) (d : Fin 3) :
    windingHol d 0 0 U * windingHol (d + 1) 0 0 U =
      zc * (windingHol (d + 1) 0 0 U * windingHol d 0 0 U) := by
  set A : ℕ → ℕ → SU2Mat := fun i j =>
    U ((planeSite d (i : Fin L) (j : Fin L), d) : (spatialTorus3D L).Edge) with hA
  set B : ℕ → ℕ → SU2Mat := fun i j =>
    U ((planeSite d (i : Fin L) (j : Fin L), d + 1) : (spatialTorus3D L).Edge) with hB
  set c : ℕ → ℕ → SU2Mat := fun i j =>
    twistElt ((planeSite d (i : Fin L) (j : Fin L), d) : (spatialTorus3D L).Plaq) with hc
  have hcen : ∀ i j x, c i j * x = x * c i j := fun i j x => twistElt_central _ x
  have hrel : ∀ i j, A i j * B (i + 1) j = c i j * (B i j * A i (j + 1)) := by
    intro i j
    have hp := hU ((planeSite d (i : Fin L) (j : Fin L), d) : (spatialTorus3D L).Plaq)
    unfold CanonicalTransferOperatorVacuum.plaqHolonomy at hp
    rw [p0_plane, p1_plane, p2_plane, p3_plane] at hp
    simp only [hA, hB, hc, Nat.cast_succ]
    rw [← hp]; group
  have hBn : ∀ j, B L j = B 0 j := fun j => by simp [hB]
  have hAn : ∀ i, A i L = A i 0 := fun i => by simp [hA]
  have key := torus_commutator A B c hcen hrel L hBn hAn
  have hP : pre (fun i => A i 0) L = windingHol d 0 0 U := by
    unfold windingHol; rw [map_finRange_eq_range]
    simp only [pre, hA, linePt_planeSite_d, Nat.cast_zero]
  have hQ : pre (fun j => B 0 j) L = windingHol (d + 1) 0 0 U := by
    unfold windingHol; rw [map_finRange_eq_range]
    simp only [pre, hB, linePt_planeSite_e, Nat.cast_zero]
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
  have hcij : ∀ i j, i < L → j < L → c i j = if i = 0 ∧ j = 0 then zc else 1 := by
    intro i j hi hj
    simp only [hc, twistElt, tHooftTwist, coord_planeSite_d, coord_planeSite_e,
      natCast_fin_eq_zero_iff hi, natCast_fin_eq_zero_iff hj]
  have hrho : pre (fun j => pre (fun i => c i j) L) L = zc := by
    rw [pre_single _ L hL1]
    · rw [pre_single _ L hL1]
      · rw [hcij 0 0 (by omega) (by omega)]; simp
      · intro i hi hiL; rw [hcij i 0 hiL (by omega)]; simp; omega
    · intro j hj hjL
      rw [pre_single _ L hL1]
      · rw [hcij 0 j (by omega) hjL]; simp; omega
      · intro i hi hiL; rw [hcij i j hiL hjL]; simp; omega
  rw [hP, hQ, hrho] at key
  exact key

/-- The three straight Polyakov loops through the origin. -/
def polyakov (U : SpatialConfig (spatialTorus3D L)) (d : Fin 3) : SU2Mat := windingHol d 0 0 U


/-! ### Symmetries of the twisted flat set -/

/-- Gauge conjugation of a plaquette holonomy. -/
lemma plaqHolonomy_gaugeAct (g : GaugeGroup (spatialTorus3D L))
    (U : SpatialConfig (spatialTorus3D L)) (p : (spatialTorus3D L).Plaq) :
    CanonicalTransferOperatorVacuum.plaqHolonomy (spatialTorus3D L)
        (gaugeAct (spatialTorus3D L) g U) p =
      g ((spatialTorus3D L).src ((spatialTorus3D L).p0 p)) *
        CanonicalTransferOperatorVacuum.plaqHolonomy (spatialTorus3D L) U p *
        (g ((spatialTorus3D L).src ((spatialTorus3D L).p0 p)))⁻¹ := by
  unfold CanonicalTransferOperatorVacuum.plaqHolonomy gaugeAct
  rw [(spatialTorus3D L).loop01 p, (spatialTorus3D L).loop12 p, (spatialTorus3D L).loop23 p,
    (spatialTorus3D L).loop30 p]
  group

/-- **Twisted flatness is gauge invariant.** -/
theorem twistedFlat_gaugeAct (g : GaugeGroup (spatialTorus3D L))
    (U : SpatialConfig (spatialTorus3D L)) (hU : TwistedFlat U) :
    TwistedFlat (gaugeAct (spatialTorus3D L) g U) := by
  intro p
  rw [plaqHolonomy_gaugeAct, hU p, ← twistElt_central, mul_assoc, mul_inv_cancel, mul_one]

/-- **Twisted flatness is invariant under every centre flip.** -/
theorem twistedFlat_flip (i : Fin 3) (c : Fin L)
    (U : SpatialConfig (spatialTorus3D L)) (hU : TwistedFlat U) :
    TwistedFlat (flipOn (centreSet i c) U) := by
  intro p
  rw [plaqHolonomy_flipOn _ (centreSet_plaqEven i c), hU p]

/-- The central class invariant `P₀ P₁ P₂`. -/
def polyClass (U : SpatialConfig (spatialTorus3D L)) : SU2Mat :=
  polyakov U 0 * polyakov U 1 * polyakov U 2

/-- **A centre flip in any direction multiplies the class invariant by `−1`.** -/
theorem polyClass_flip (i : Fin 3) (c : Fin L) (U : SpatialConfig (spatialTorus3D L)) :
    polyClass (flipOn (centreSet i c) U) = zc * polyClass U := by
  unfold polyClass polyakov
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · rw [windingHol_centreFlip_same, windingHol_centreFlip_other (show (0 : Fin 3) ≠ 1 by decide),
      windingHol_centreFlip_other (show (0 : Fin 3) ≠ 2 by decide)]
    simp only [mul_assoc]
  · rw [windingHol_centreFlip_same, windingHol_centreFlip_other (show (1 : Fin 3) ≠ 0 by decide),
      windingHol_centreFlip_other (show (1 : Fin 3) ≠ 2 by decide)]
    rw [mul_negOne_mul]; simp only [mul_assoc]
  · rw [windingHol_centreFlip_same, windingHol_centreFlip_other (show (2 : Fin 3) ≠ 0 by decide),
      windingHol_centreFlip_other (show (2 : Fin 3) ≠ 1 by decide)]
    rw [mul_negOne_mul]

/-- The three Polyakov loops of a twisted flat configuration pairwise anticommute. -/
theorem twistedFlat_polyakov_triple (U : SpatialConfig (spatialTorus3D L)) (hU : TwistedFlat U) :
    polyakov U 0 * polyakov U 1 = zc * (polyakov U 1 * polyakov U 0) ∧
    polyakov U 1 * polyakov U 2 = zc * (polyakov U 2 * polyakov U 1) ∧
    polyakov U 2 * polyakov U 0 = zc * (polyakov U 0 * polyakov U 2) :=
  ⟨twistedFlat_polyakov_anticomm U hU 0, twistedFlat_polyakov_anticomm U hU 1,
    twistedFlat_polyakov_anticomm U hU 2⟩

/-! ### Existence: the twist-eater -/

/-- Twist-eater configuration: link `(x, d)` carries `Ω d` if `x_d = 0`, else `1`. -/
def twistEater (Ω : Fin 3 → SU2Mat) : SpatialConfig (spatialTorus3D L) :=
  fun e => if coord e.1 e.2 = 0 then Ω e.2 else 1

lemma plaq_geom (p : (spatialTorus3D L).Plaq) :
    ((spatialTorus3D L).p0 p).2 = p.2 ∧ coord ((spatialTorus3D L).p0 p).1 p.2 = coord p.1 p.2 ∧
    ((spatialTorus3D L).p1 p).2 = p.2 + 1 ∧
      coord ((spatialTorus3D L).p1 p).1 (p.2 + 1) = coord p.1 (p.2 + 1) ∧
    ((spatialTorus3D L).p2 p).2 = p.2 ∧ coord ((spatialTorus3D L).p2 p).1 p.2 = coord p.1 p.2 ∧
    ((spatialTorus3D L).p3 p).2 = p.2 + 1 ∧
      coord ((spatialTorus3D L).p3 p).1 (p.2 + 1) = coord p.1 (p.2 + 1) := by
  rcases p with ⟨⟨x, y, z⟩, d⟩
  fin_cases d <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The twist-eater is twisted flat** whenever consecutive `Ω`'s anticommute. -/
theorem twistEater_flat (Ω : Fin 3 → SU2Mat) (hΩ : ∀ d, Ω d * Ω (d + 1) = zc * (Ω (d + 1) * Ω d)) :
    TwistedFlat (twistEater (L := L) Ω) := by
  intro p
  obtain ⟨h0, h0c, h1, h1c, h2, h2c, h3, h3c⟩ := plaq_geom p
  unfold CanonicalTransferOperatorVacuum.plaqHolonomy twistEater twistElt tHooftTwist
  rw [h0, h1, h2, h3, h0c, h1c, h2c, h3c]
  by_cases ha : coord p.1 p.2 = 0 <;> by_cases hb : coord p.1 (p.2 + 1) = 0
  · simp only [ha, hb, if_true, and_self]
    rw [hΩ]; group
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]

/-- The standard twist-eater `Ω = (sI, sJ, sK)`. -/
theorem twistedFlat_nonempty : ∃ U : SpatialConfig (spatialTorus3D L), TwistedFlat U := by
  refine ⟨twistEater ![sI, sJ, sK], twistEater_flat _ ?_⟩
  intro d
  fin_cases d
  · exact sI_sJ_anticomm
  · exact sJ_sK_anticomm
  · exact sK_sI_anticomm

/-! ### Flat = maximisers of the twisted action -/

/-- Local abbreviation for the imported plaquette sign
`TwistedBoxTransfer.twSign (spatialTorus3D L) tHooftTwist`. -/
local notation "twSign" => MathIR.YM.TwistedBoxTransfer.twSign (spatialTorus3D _) tHooftTwist

/-- The imported twisted action, unfolded: `∑_p σ_p · ½ Re Tr U_p`. -/
lemma twistedSpatialWilsonAction_eq (U : SpatialConfig (spatialTorus3D L)) :
    twistedSpatialWilsonAction U = ∑ p : (spatialTorus3D L).Plaq,
      twSign p * halfReTr (CanonicalTransferOperatorVacuum.plaqHolonomy (spatialTorus3D L) U p) :=
  rfl

lemma halfReTr_eq_quat_re (X : SU2Mat) : halfReTr X = (φ X).val.re := by
  rw [halfReTr_eq_coord0]; rfl

lemma eq_one_of_halfReTr_eq_one {X : SU2Mat} (h : halfReTr X = 1) : X = 1 := by
  rw [halfReTr_eq_quat_re] at h
  have hn := (φ X).normSq_eq_one
  rw [normSq_def', h] at hn
  have h1 : (φ X).val.imI = 0 := by nlinarith
  have h2 : (φ X).val.imJ = 0 := by nlinarith
  have h3 : (φ X).val.imK = 0 := by nlinarith
  rw [su2_eq_iff, map_one]
  ext <;> simp [h, h1, h2, h3]

lemma halfReTr_le_one (X : SU2Mat) : halfReTr X ≤ 1 := (halfReTr_mem_Icc X).2

lemma twSign_term_le (p : (spatialTorus3D L).Plaq) (X : SU2Mat) : twSign p * halfReTr X ≤ 1 := by
  unfold MathIR.YM.TwistedBoxTransfer.twSign; split_ifs
  · have := (halfReTr_mem_Icc X).1; linarith
  · simpa using halfReTr_le_one X

lemma twSign_term_eq_one_iff (p : (spatialTorus3D L).Plaq) (X : SU2Mat) :
    twSign p * halfReTr X = 1 ↔ X = twistElt p := by
  unfold MathIR.YM.TwistedBoxTransfer.twSign twistElt; split_ifs
  · constructor
    · intro h
      have h' : halfReTr (zc * X) = 1 := by rw [halfReTr_su2NegOne_mul]; linarith
      have := eq_one_of_halfReTr_eq_one h'
      calc X = zc * (zc * X) := (negOne_negOne_mul X).symm
        _ = zc := by rw [this, mul_one]
    · rintro rfl
      have : halfReTr (zc * zc) = 1 := by rw [negOne_mul_negOne, halfReTr_one]
      rw [halfReTr_su2NegOne_mul] at this; linarith
  · constructor
    · intro h; exact eq_one_of_halfReTr_eq_one (by simpa using h)
    · rintro rfl; simp [halfReTr_one]

/-- **Twisted flat configurations are exactly the maximisers of the twisted action**
(`S_tw ≤ |P|`, with equality iff twisted flat). -/
theorem twistedFlat_iff_action_max (U : SpatialConfig (spatialTorus3D L)) :
    TwistedFlat U ↔
      twistedSpatialWilsonAction U = (Fintype.card (spatialTorus3D L).Plaq : ℝ) := by
  have hcard : (Fintype.card (spatialTorus3D L).Plaq : ℝ) =
      ∑ _p : (spatialTorus3D L).Plaq, (1 : ℝ) := by simp
  rw [hcard, twistedSpatialWilsonAction_eq,
    Finset.sum_eq_sum_iff_of_le (fun p _ => twSign_term_le p _)]
  simp only [Finset.mem_univ, true_implies, twSign_term_eq_one_iff]
  rfl

theorem twistedSpatialWilsonAction_le (U : SpatialConfig (spatialTorus3D L)) :
    twistedSpatialWilsonAction U ≤ (Fintype.card (spatialTorus3D L).Plaq : ℝ) := by
  rw [twistedSpatialWilsonAction_eq]
  calc _ ≤ ∑ _p : (spatialTorus3D L).Plaq, (1 : ℝ) :=
        Finset.sum_le_sum fun p _ => twSign_term_le p _
    _ = _ := by simp

/-! ### Headline -/

/-- **`twisted_flat_unique_mod_centre` (holonomy level).**  On `spatialTorus3D L` with the
`(1,1,1)` twist:
(1) the twisted flat set (= maximisers of the twisted action) is nonempty;
(2) for every twisted flat `U` the Polyakov triple through the origin lies in exactly one of
    two simultaneous-conjugacy classes, `(sI, sJ, sK)` (class invariant `P₀P₁P₂ = −1`) or
    `(sI, sJ, −sK)` (class invariant `+1`): no continuous holonomy moduli;
(3) the flat set is invariant under gauge transformations and centre flips;
(4) every centre flip exchanges the two classes.
The identification of the flat set with finitely many GAUGE ORBITS (flat connection
determined by its holonomy up to gauge) is not proved here; see the report. -/
theorem twisted_flat_unique_mod_centre :
    (∃ U : SpatialConfig (spatialTorus3D L), TwistedFlat U) ∧
    (∀ U : SpatialConfig (spatialTorus3D L), TwistedFlat U →
      (polyClass U = zc ∧ ∃ g : SU2Mat, g⁻¹ * polyakov U 0 * g = sI ∧
          g⁻¹ * polyakov U 1 * g = sJ ∧ g⁻¹ * polyakov U 2 * g = sK) ∨
      (polyClass U = 1 ∧ ∃ g : SU2Mat, g⁻¹ * polyakov U 0 * g = sI ∧
          g⁻¹ * polyakov U 1 * g = sJ ∧ g⁻¹ * polyakov U 2 * g = zc * sK)) ∧
    (∀ (g : GaugeGroup (spatialTorus3D L)) (U : SpatialConfig (spatialTorus3D L)),
      TwistedFlat U → TwistedFlat (gaugeAct (spatialTorus3D L) g U)) ∧
    (∀ (i : Fin 3) (c : Fin L) (U : SpatialConfig (spatialTorus3D L)),
      TwistedFlat U → TwistedFlat (flipOn (centreSet i c) U) ∧
        polyClass (flipOn (centreSet i c) U) = zc * polyClass U) := by
  refine ⟨twistedFlat_nonempty, fun U hU => ?_, fun g U hU => twistedFlat_gaugeAct g U hU,
    fun i c U hU => ⟨twistedFlat_flip i c U hU, polyClass_flip i c U⟩⟩
  obtain ⟨h01, h12, h20⟩ := twistedFlat_polyakov_triple U hU
  exact su2_anticomm_triple_classes _ _ _ h01 h12 h20

/-- **Both classes are inhabited by twisted flat configurations**: the twist-eater and its
image under a centre flip. -/
theorem both_classes_inhabited :
    (∃ U : SpatialConfig (spatialTorus3D L), TwistedFlat U ∧ polyClass U = zc) ∧
    (∃ U : SpatialConfig (spatialTorus3D L), TwistedFlat U ∧ polyClass U = 1) := by
  obtain ⟨U, hU⟩ := twistedFlat_nonempty (L := L)
  have hflip := twistedFlat_flip 0 0 U hU
  have hcl := polyClass_flip (0 : Fin 3) (0 : Fin L) U
  rcases (twisted_flat_unique_mod_centre (L := L)).2.1 U hU with ⟨h, -⟩ | ⟨h, -⟩
  · refine ⟨⟨U, hU, h⟩, ⟨_, hflip, ?_⟩⟩
    rw [hcl, h, negOne_mul_negOne]
  · refine ⟨⟨_, hflip, ?_⟩, ⟨U, hU, h⟩⟩
    rw [hcl, h, mul_one]

/-- **Centre-even holonomy functionals are constant on the twisted flat set.**  If `Φ` is
invariant under simultaneous conjugation and under `P₂ ↦ −P₂`, then `Φ(P₀,P₁,P₂)` takes the
single value `Φ(sI, sJ, sK)` on every twisted flat configuration ("unique classical vacuum
mod centre", at the level of the Polyakov holonomy). -/
theorem twistedFlat_centreEven_holonomy_const (Φ : SU2Mat → SU2Mat → SU2Mat → ℝ)
    (hconj : ∀ g x y w : SU2Mat, Φ (g⁻¹ * x * g) (g⁻¹ * y * g) (g⁻¹ * w * g) = Φ x y w)
    (hflip : ∀ x y w : SU2Mat, Φ x y (zc * w) = Φ x y w)
    (U : SpatialConfig (spatialTorus3D L)) (hU : TwistedFlat U) :
    Φ (polyakov U 0) (polyakov U 1) (polyakov U 2) = Φ sI sJ sK := by
  obtain ⟨h01, h12, h20⟩ := twistedFlat_polyakov_triple U hU
  exact anticomm_invariant_const Φ hconj hflip _ _ _ h01 h12 h20

/-! ### Quadratic-level remark: colour components are antiperiodic in the twist-eater -/

lemma conj_of_anticomm {A B : SU2Mat} (h : A * B = zc * (B * A)) : A * B * A⁻¹ = zc * B := by
  rw [h, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]

/-- **Adjoint sign table of the twist-eater `Ω = (sI, sJ, sK)`.**  Conjugation by `Ω_d`
fixes the `d`-th colour direction and negates the other two.  Consequently, for the
linearised gauge field around the twist-eater, colour component `a` obeys antiperiodic
boundary conditions in the two directions `d ≠ a` (the quadratic-level reading is written,
not formalised). -/
theorem twistEater_adjoint_signs :
    sI * sJ * sI⁻¹ = zc * sJ ∧ sI * sK * sI⁻¹ = zc * sK ∧
    sJ * sK * sJ⁻¹ = zc * sK ∧ sJ * sI * sJ⁻¹ = zc * sI ∧
    sK * sI * sK⁻¹ = zc * sI ∧ sK * sJ * sK⁻¹ = zc * sJ := by
  have hIK : sI * sK = zc * (sK * sI) := by
    rw [sK_sI_anticomm, ← mul_assoc, negOne_mul_negOne, one_mul]
  have hJI : sJ * sI = zc * (sI * sJ) := by
    rw [sI_sJ_anticomm, ← mul_assoc, negOne_mul_negOne, one_mul]
  have hKJ : sK * sJ = zc * (sJ * sK) := by
    rw [sJ_sK_anticomm, ← mul_assoc, negOne_mul_negOne, one_mul]
  exact ⟨conj_of_anticomm sI_sJ_anticomm, conj_of_anticomm hIK, conj_of_anticomm sJ_sK_anticomm,
    conj_of_anticomm hJI, conj_of_anticomm sK_sI_anticomm, conj_of_anticomm hKJ⟩

end Lattice

end

/-! ## Axiom audit -/

#print axioms pure_of_anticomm
#print axioms anticomm_of_pure
#print axioms quat_anticomm_triple
#print axioms su2_anticomm_triple
#print axioms su2_anticomm_triple_classes
#print axioms su2_anticomm_triple_classes_exclusive
#print axioms anticomm_invariant_const
#print axioms torus_commutator
#print axioms twistedFlat_polyakov_anticomm
#print axioms twistedFlat_gaugeAct
#print axioms twistedFlat_flip
#print axioms polyClass_flip
#print axioms twistEater_flat
#print axioms twistedFlat_nonempty
#print axioms twistedFlat_iff_action_max
#print axioms twisted_flat_unique_mod_centre
#print axioms both_classes_inhabited
#print axioms twistedFlat_centreEven_holonomy_const
#print axioms twistEater_adjoint_signs

end MathIR.YM.TwistedBoxFlat
