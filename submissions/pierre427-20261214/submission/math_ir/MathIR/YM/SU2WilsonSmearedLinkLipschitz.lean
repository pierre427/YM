import MathIR.YM.SU2WilsonSmearedDirichletDischarge

/-!
  MathIR/YM/SU2WilsonSmearedLinkLipschitz.lean
  --------------------------------------------
  Toolchain: Lean 4.32.0 + targeted Mathlib submodules (zero `sorry`, standard axioms only).

  Phase 4 premise discharge for `hLip` in `SU2WilsonSmearedDirichletDischarge`:

  1. **Unconditional exact link-Lipschitz constant at `n = 0` (`barePlaqSum_link_lipschitz`,
     `barePlaqSum_oneStepDirichletEnergy_le`):**
     Using exact `S³` multiplication/inversion isometries (`qDist_mul_left`, `qDist_mul_right`,
     `qDist_inv`), 1-Lipschitzness of `halfReTr`, and injectivity of `p0, p1, p2, p3` on
     `spatialTorus3D M`, proves unconditionally for all `U, V : SpatialConfig (spatialTorus3D M)`:
       `(smearedSpatialPlaqSumObs S α 0 U - smearedSpatialPlaqSumObs S α 0 V)²
          ≤ (16 * |S.Edge|) * ∑ e, sqNorm4 (q(U e) - q(V e))`,
     and therefore discharges `hLip` unconditionally at `n = 0`:
       `oneStepDirichletEnergy S E (smearedSpatialPlaqVec S E α 0)
          ≤ (16 * |S.Edge|) * twoSliceExpectedTemporalDefect S E`
     (completely `hLip`-free and `hNonzero`-free!).

  2. **Sharp `1 / √c` polar-projection Lipschitz bound (`projSU2_qDist_le_of_normSq_ge`):**
     Via the exact algebraic identity
       `‖x - y‖² - c ‖x/‖x‖ - y/‖y‖‖² = (‖x‖ - ‖y‖)² + 2(‖x‖‖y‖ - c)(1 - ⟨x̂, ŷ⟩) ≥ 0`,
     proves for all `IsQuatMat M₁, M₂` with `0 < c ≤ quatNormSq M₁, quatNormSq M₂`:
       `qDist (projSU2 M₁ fb₁) (projSU2 M₂ fb₂) ≤ (Real.sqrt c)⁻¹ * qMatNorm (M₁ - M₂)`.

  3. **Exact recursive local small-field Lipschitz bound for `n`-step APE smearing
     (`apeSmearStep_l1_lipschitz_of_smallField`, `apeSmear_l1_lipschitz_of_smallField`,
      `smearedPlaqSum_link_lipschitz_of_smallField`):**
     On any `SpatialSlice` with injective `p0, p1, p2, p3` (including `spatialTorus3D M`),
     for `0 ≤ α ≤ 1` and `0 < c`, whenever all `k`-step iterates (`k < n`) of `U, V` stay in
     the small-field region `∀ e, c ≤ quatNormSq (apeStapleSumMat S α _ e)`:
       `∑ e, qDist (apeSmear S α n U e) (apeSmear S α n V e)
          ≤ ((1 + 11 * α) / Real.sqrt c) ^ n * ∑ e, qDist (U e) (V e)`,
     yielding `L_lip(n)² = 16 * |S.Edge| * ((1 + 11 * α) / Real.sqrt c) ^ (2 * n)`.

  `what_it_does_not_establish`:
  - Does NOT prove a uniform-in-`n` (non-exponential) Lipschitz bound for `n = ⌊r₀ / a⌋²`
    APE steps (the worst-case triangle-inequality recursion grows as `((1 + 11 α) / √c)^n`;
    obtaining `O(1/r)` sensitivity at `n ~ r²` requires weak-coupling cancellation and
    probabilistic small-field control).
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators RealInnerProductSpace
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2WilsonSlabSurvivalToContinuum
open MathIR.YM.SU2WilsonSmearedPlaquetteDirichlet
open MathIR.YM.SU2WilsonSmearedDirichletDischarge
open MathIR.Bridge.CompactGroupOSInstantiation

namespace MathIR.YM.SU2WilsonSmearedLinkLipschitz

/-! ## 1. Exact `S³` / quaternion norm and isometries on `SU2Mat` -/

/-- Euclidean norm on `ℝ⁴`: `‖x‖₂ = √(sqNorm4 x)`. -/
def norm4 (x : Fin 4 → ℝ) : ℝ := Real.sqrt (sqNorm4 x)

/-- Chordal `S³` distance on `SU2Mat`: `qDist A B = ‖q(A) - q(B)‖₂`. -/
def qDist (A B : SU2Mat) : ℝ :=
  norm4 (fun i => (su2ToS3 A).1 i - (su2ToS3 B).1 i)

/-- Quaternion Euclidean norm of a `2 × 2` matrix: `qMatNorm M = √(quatNormSq M)`. -/
def qMatNorm (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  Real.sqrt (quatNormSq M)

theorem sqNorm4_nonneg (x : Fin 4 → ℝ) : 0 ≤ sqNorm4 x := by
  unfold sqNorm4; positivity

theorem norm4_nonneg (x : Fin 4 → ℝ) : 0 ≤ norm4 x :=
  Real.sqrt_nonneg _

theorem qDist_nonneg (A B : SU2Mat) : 0 ≤ qDist A B :=
  norm4_nonneg _

theorem qMatNorm_nonneg (M : Matrix (Fin 2) (Fin 2) ℂ) : 0 ≤ qMatNorm M :=
  Real.sqrt_nonneg _

theorem norm4_sq (x : Fin 4 → ℝ) : norm4 x ^ 2 = sqNorm4 x :=
  Real.sq_sqrt (sqNorm4_nonneg x)

theorem qDist_sq (A B : SU2Mat) :
    qDist A B ^ 2 = sqNorm4 (fun i => (su2ToS3 A).1 i - (su2ToS3 B).1 i) :=
  norm4_sq _

theorem norm4_zero : norm4 (fun _ => 0) = 0 := by
  unfold norm4 sqNorm4; simp

theorem norm4_smul (c : ℝ) (x : Fin 4 → ℝ) :
    norm4 (fun i => c * x i) = |c| * norm4 x := by
  unfold norm4 sqNorm4
  have h : (c * x 0) ^ 2 + (c * x 1) ^ 2 + (c * x 2) ^ 2 + (c * x 3) ^ 2 =
      c ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Exact Cauchy–Schwarz inequality on `ℝ⁴`. -/
theorem dot4_le_norm4_mul (x y : Fin 4 → ℝ) :
    x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 ≤ norm4 x * norm4 y := by
  have hsq :
      (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3) ^ 2 ≤ sqNorm4 x * sqNorm4 y := by
    unfold sqNorm4
    nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0), sq_nonneg (x 0 * y 2 - x 2 * y 0),
      sq_nonneg (x 0 * y 3 - x 3 * y 0), sq_nonneg (x 1 * y 2 - x 2 * y 1),
      sq_nonneg (x 1 * y 3 - x 3 * y 1), sq_nonneg (x 2 * y 3 - x 3 * y 2)]
  have hmul : (norm4 x * norm4 y) ^ 2 = sqNorm4 x * sqNorm4 y := by
    rw [mul_pow, norm4_sq, norm4_sq]
  have hle : |x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3| ≤ norm4 x * norm4 y := by
    apply le_of_sq_le_sq _ (mul_nonneg (norm4_nonneg x) (norm4_nonneg y))
    rw [sq_abs, hmul]
    exact hsq
  exact (le_abs_self _).trans hle

/-- Triangle inequality for `norm4` on `ℝ⁴`. -/
theorem norm4_add_le (x y : Fin 4 → ℝ) :
    norm4 (fun i => x i + y i) ≤ norm4 x + norm4 y := by
  apply le_of_sq_le_sq _ (add_nonneg (norm4_nonneg x) (norm4_nonneg y))
  rw [norm4_sq, add_sq, norm4_sq, norm4_sq]
  have hcs := dot4_le_norm4_mul x y
  unfold sqNorm4
  linarith

theorem qDist_triangle (A B C : SU2Mat) : qDist A C ≤ qDist A B + qDist B C := by
  have hfun : (fun i => (su2ToS3 A).1 i - (su2ToS3 C).1 i) =
      fun i => ((su2ToS3 A).1 i - (su2ToS3 B).1 i) + ((su2ToS3 B).1 i - (su2ToS3 C).1 i) := by
    funext i; ring
  unfold qDist
  rw [hfun]
  exact norm4_add_le _ _

theorem qDist_symm (A B : SU2Mat) : qDist A B = qDist B A := by
  unfold qDist norm4 sqNorm4
  congr 1; ring

theorem qDist_mul_left (C A B : SU2Mat) : qDist (C * A) (C * B) = qDist A B := by
  unfold qDist norm4
  rw [quatDiffSq_eq_two_mul_temporalDefect, quatDiffSq_eq_two_mul_temporalDefect]
  congr 2
  have h1 : (C * A) * (C * B)⁻¹ = C * (A * B⁻¹) * C⁻¹ := by group
  rw [h1]
  unfold halfReTr
  have htr : (C * (A * B⁻¹) * C⁻¹).val.trace = (A * B⁻¹).val.trace := by
    change (C.val * (A * B⁻¹).val * (C⁻¹).val).trace = _
    rw [Matrix.trace_mul_cycle]
    have hinv : (C⁻¹).val * C.val = 1 := C.unitary_left
    rw [hinv, Matrix.one_mul]
  rw [htr]

theorem qDist_mul_right (A B C : SU2Mat) : qDist (A * C) (B * C) = qDist A B := by
  unfold qDist norm4
  rw [quatDiffSq_eq_two_mul_temporalDefect, quatDiffSq_eq_two_mul_temporalDefect]
  congr 2
  have h1 : (A * C) * (B * C)⁻¹ = A * B⁻¹ := by group
  rw [h1]

theorem qDist_inv (A B : SU2Mat) : qDist A⁻¹ B⁻¹ = qDist A B := by
  have h := qDist_mul_left A (A⁻¹) (B⁻¹)
  rw [mul_inv_cancel] at h
  have h2 := qDist_mul_right 1 (A * B⁻¹) B
  rw [one_mul, inv_mul_cancel_right] at h2
  rw [← h, ← h2, qDist_symm]

theorem abs_halfReTr_sub_le_qDist (A B : SU2Mat) :
    |halfReTr A - halfReTr B| ≤ qDist A B := by
  have hA : halfReTr A = (su2ToS3 A).1 0 := halfReTr_eq_coord0 A
  have hB : halfReTr B = (su2ToS3 B).1 0 := halfReTr_eq_coord0 B
  rw [hA, hB]
  apply le_of_sq_le_sq _ (qDist_nonneg A B)
  rw [sq_abs, qDist_sq]
  unfold sqNorm4
  linarith [sq_nonneg ((su2ToS3 A).1 1 - (su2ToS3 B).1 1),
    sq_nonneg ((su2ToS3 A).1 2 - (su2ToS3 B).1 2),
    sq_nonneg ((su2ToS3 A).1 3 - (su2ToS3 B).1 3)]

/-- 3-link product Lipschitz bound in `qDist`. -/
theorem qDist_mul3_le (A₁ A₂ A₃ B₁ B₂ B₃ : SU2Mat) :
    qDist (A₁ * A₂ * A₃) (B₁ * B₂ * B₃) ≤ qDist A₁ B₁ + qDist A₂ B₂ + qDist A₃ B₃ := by
  calc qDist (A₁ * A₂ * A₃) (B₁ * B₂ * B₃)
      ≤ qDist (A₁ * A₂ * A₃) (B₁ * A₂ * A₃) + qDist (B₁ * A₂ * A₃) (B₁ * B₂ * B₃) :=
        qDist_triangle _ _ _
    _ ≤ qDist (A₁ * A₂ * A₃) (B₁ * A₂ * A₃) +
          (qDist (B₁ * A₂ * A₃) (B₁ * B₂ * A₃) + qDist (B₁ * B₂ * A₃) (B₁ * B₂ * B₃)) :=
        add_le_add le_rfl (qDist_triangle _ _ _)
    _ = qDist A₁ B₁ + (qDist A₂ B₂ + qDist A₃ B₃) := by
        rw [qDist_mul_right, qDist_mul_right, qDist_mul_right, qDist_mul_left,
          qDist_mul_left]
    _ = qDist A₁ B₁ + qDist A₂ B₂ + qDist A₃ B₃ := by ring

/-- 4-link plaquette holonomy Lipschitz bound in `qDist`. -/
theorem qDist_plaqHolonomy_le (S : SpatialSlice) (U V : SpatialConfig S) (p : S.Plaq) :
    qDist (plaqHolonomy S U p) (plaqHolonomy S V p) ≤
      qDist (U (S.p0 p)) (V (S.p0 p)) + qDist (U (S.p1 p)) (V (S.p1 p)) +
      qDist (U (S.p2 p)) (V (S.p2 p)) + qDist (U (S.p3 p)) (V (S.p3 p)) := by
  unfold plaqHolonomy
  calc qDist (U (S.p0 p) * U (S.p1 p) * (U (S.p2 p))⁻¹ * (U (S.p3 p))⁻¹)
        (V (S.p0 p) * V (S.p1 p) * (V (S.p2 p))⁻¹ * (V (S.p3 p))⁻¹)
      ≤ qDist (U (S.p0 p) * U (S.p1 p) * (U (S.p2 p))⁻¹ * (U (S.p3 p))⁻¹)
          (V (S.p0 p) * V (S.p1 p) * (V (S.p2 p))⁻¹ * (U (S.p3 p))⁻¹) +
        qDist (V (S.p0 p) * V (S.p1 p) * (V (S.p2 p))⁻¹ * (U (S.p3 p))⁻¹)
          (V (S.p0 p) * V (S.p1 p) * (V (S.p2 p))⁻¹ * (V (S.p3 p))⁻¹) :=
        qDist_triangle _ _ _
    _ = qDist (U (S.p0 p) * U (S.p1 p) * (U (S.p2 p))⁻¹)
          (V (S.p0 p) * V (S.p1 p) * (V (S.p2 p))⁻¹) +
        qDist (U (S.p3 p))⁻¹ (V (S.p3 p))⁻¹ := by
        rw [qDist_mul_right, qDist_mul_left]
    _ ≤ (qDist (U (S.p0 p)) (V (S.p0 p)) + qDist (U (S.p1 p)) (V (S.p1 p)) +
          qDist (U (S.p2 p))⁻¹ (V (S.p2 p))⁻¹) + qDist (U (S.p3 p))⁻¹ (V (S.p3 p))⁻¹ :=
        add_le_add (qDist_mul3_le (U (S.p0 p)) (U (S.p1 p)) (U (S.p2 p))⁻¹
          (V (S.p0 p)) (V (S.p1 p)) (V (S.p2 p))⁻¹) le_rfl
    _ = _ := by rw [qDist_inv, qDist_inv]

/-! ## 2. Unconditional exact link-Lipschitz constant at `n = 0` (`hLip` discharge) -/

private theorem sum_comp_le_of_injective {S : SpatialSlice} (f : S.Plaq → S.Edge)
    (hf : Function.Injective f) (g : S.Edge → ℝ) (hg : ∀ e, 0 ≤ g e) :
    ∑ p : S.Plaq, g (f p) ≤ ∑ e : S.Edge, g e := by
  have h1 : ∑ p : S.Plaq, g (f p) = ∑ e ∈ Finset.univ.image f, g e :=
    (Finset.sum_image fun a _ b _ h => hf h).symm
  rw [h1]
  exact Finset.sum_le_univ_sum_of_nonneg hg

/-- Exact `ℓ¹` link-Lipschitz bound for `spatialWilsonAction` on any `SpatialSlice` with
injective `p0, p1, p2, p3`: constant `4`. -/
theorem abs_spatialWilsonAction_sub_le {S : SpatialSlice}
    (h0 : Function.Injective S.p0) (h1 : Function.Injective S.p1)
    (h2 : Function.Injective S.p2) (h3 : Function.Injective S.p3)
    (U V : SpatialConfig S) :
    |spatialWilsonAction S U - spatialWilsonAction S V| ≤
      4 * ∑ e : S.Edge, qDist (U e) (V e) := by
  unfold spatialWilsonAction
  rw [← Finset.sum_sub_distrib]
  calc |∑ p : S.Plaq, (halfReTr (plaqHolonomy S U p) - halfReTr (plaqHolonomy S V p))|
      ≤ ∑ p : S.Plaq, |halfReTr (plaqHolonomy S U p) - halfReTr (plaqHolonomy S V p)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p : S.Plaq, (qDist (U (S.p0 p)) (V (S.p0 p)) + qDist (U (S.p1 p)) (V (S.p1 p)) +
          qDist (U (S.p2 p)) (V (S.p2 p)) + qDist (U (S.p3 p)) (V (S.p3 p))) :=
        Finset.sum_le_sum fun p _ =>
          (abs_halfReTr_sub_le_qDist _ _).trans (qDist_plaqHolonomy_le S U V p)
    _ = (∑ p : S.Plaq, qDist (U (S.p0 p)) (V (S.p0 p))) +
        (∑ p : S.Plaq, qDist (U (S.p1 p)) (V (S.p1 p))) +
        (∑ p : S.Plaq, qDist (U (S.p2 p)) (V (S.p2 p))) +
        (∑ p : S.Plaq, qDist (U (S.p3 p)) (V (S.p3 p))) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ (∑ e : S.Edge, qDist (U e) (V e)) + (∑ e : S.Edge, qDist (U e) (V e)) +
        (∑ e : S.Edge, qDist (U e) (V e)) + (∑ e : S.Edge, qDist (U e) (V e)) := by
        have hg : ∀ e, 0 ≤ qDist (U e) (V e) := fun e => qDist_nonneg _ _
        linarith [sum_comp_le_of_injective S.p0 h0 _ hg,
          sum_comp_le_of_injective S.p1 h1 _ hg,
          sum_comp_le_of_injective S.p2 h2 _ hg,
          sum_comp_le_of_injective S.p3 h3 _ hg]
    _ = 4 * ∑ e : S.Edge, qDist (U e) (V e) := by ring

private theorem spatialTorus3D_p0_inj' (M : ℕ) [NeZero M] :
    Function.Injective (spatialTorus3D M).p0 := by
  intro ⟨x, d⟩ ⟨y, e⟩ h
  fin_cases d <;> fin_cases e <;> simp [spatialTorus3D] at h <;> exact Prod.ext h rfl

private theorem spatialTorus3D_p1_inj' (M : ℕ) [NeZero M] :
    Function.Injective (spatialTorus3D M).p1 := by
  intro ⟨⟨x1, x2, x3⟩, d⟩ ⟨⟨y1, y2, y3⟩, e⟩ h
  fin_cases d <;> fin_cases e <;> simp [spatialTorus3D] at h <;>
    rcases h with ⟨rfl, rfl, rfl⟩ <;> rfl

private theorem spatialTorus3D_p2_inj' (M : ℕ) [NeZero M] :
    Function.Injective (spatialTorus3D M).p2 := by
  intro ⟨⟨x1, x2, x3⟩, d⟩ ⟨⟨y1, y2, y3⟩, e⟩ h
  fin_cases d <;> fin_cases e <;> simp [spatialTorus3D] at h <;>
    rcases h with ⟨rfl, rfl, rfl⟩ <;> rfl

private theorem spatialTorus3D_p3_inj' (M : ℕ) [NeZero M] :
    Function.Injective (spatialTorus3D M).p3 := by
  intro ⟨x, d⟩ ⟨y, e⟩ h
  fin_cases d <;> fin_cases e <;> simp [spatialTorus3D] at h <;> exact Prod.ext h rfl

/-- **Unconditional exact link-Lipschitz constant at `n = 0` on `spatialTorus3D M`:**
discharges `hLip` unconditionally with `L_lip² = 16 * |S.Edge|`. -/
theorem barePlaqSum_link_lipschitz (M : ℕ) [NeZero M] (α : ℝ)
    (U V : SpatialConfig (spatialTorus3D M)) :
    (smearedSpatialPlaqSumObs (spatialTorus3D M) α 0 U -
      smearedSpatialPlaqSumObs (spatialTorus3D M) α 0 V) ^ 2 ≤
      (Real.sqrt (16 * (Fintype.card (spatialTorus3D M).Edge : ℝ))) ^ 2 *
        ∑ e : (spatialTorus3D M).Edge,
          sqNorm4 (fun i => (su2ToS3 (U e)).1 i - (su2ToS3 (V e)).1 i) := by
  let S := spatialTorus3D M
  have hobs : ∀ W, smearedSpatialPlaqSumObs S α 0 W = spatialWilsonAction S W := fun _ => rfl
  rw [hobs U, hobs V, Real.sq_sqrt (by positivity)]
  have h1 := abs_spatialWilsonAction_sub_le
    (spatialTorus3D_p0_inj' M) (spatialTorus3D_p1_inj' M)
    (spatialTorus3D_p2_inj' M) (spatialTorus3D_p3_inj' M) U V
  have hcs :
      (∑ e : S.Edge, qDist (U e) (V e)) ^ 2 ≤
        (Fintype.card S.Edge : ℝ) * ∑ e : S.Edge, qDist (U e) (V e) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset S.Edge))
      (f := fun e => qDist (U e) (V e))
    simpa only [Finset.card_univ] using h
  have hsq : (spatialWilsonAction S U - spatialWilsonAction S V) ^ 2 ≤
      (4 * ∑ e : S.Edge, qDist (U e) (V e)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc (spatialWilsonAction S U - spatialWilsonAction S V) ^ 2
      ≤ 16 * (∑ e : S.Edge, qDist (U e) (V e)) ^ 2 := by linarith
    _ ≤ 16 * ((Fintype.card S.Edge : ℝ) * ∑ e : S.Edge, qDist (U e) (V e) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by norm_num)
    _ = 16 * (Fintype.card S.Edge : ℝ) *
          ∑ e : S.Edge, sqNorm4 (fun i => (su2ToS3 (U e)).1 i - (su2ToS3 (V e)).1 i) := by
        simp_rw [qDist_sq]; ring

/-- **Completely `hLip`-free, `hNonzero`-free two-slice Dirichlet bound at `n = 0`:**
on any `spatialTorus3D M`, for every `β : ℝ` and `PrincipalEigenpair`,
  `oneStepDirichletEnergy ≤ (16 * |S.Edge|) * twoSliceExpectedTemporalDefect`. -/
theorem barePlaqSum_oneStepDirichletEnergy_le (M : ℕ) [NeZero M] {β α : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D M) β) :
    oneStepDirichletEnergy (spatialTorus3D M) E
        (smearedSpatialPlaqVec (spatialTorus3D M) E α 0) ≤
      (16 * (Fintype.card (spatialTorus3D M).Edge : ℝ)) *
        twoSliceExpectedTemporalDefect (spatialTorus3D M) E := by
  have h := oneStepDirichletEnergy_le_of_lip_temporalDefect (spatialTorus3D M) E
    (smearedSpatialPlaqSumObs (spatialTorus3D M) α 0)
    (smearedSpatialPlaqSumObs_gaugeInvariant (spatialTorus3D M) α 0)
    (barePlaqSum_link_lipschitz M α)
  rwa [Real.sq_sqrt (by positivity)] at h

/-! ## 3. Sharp `1 / √c` polar-projection Lipschitz bound & `n`-step APE recursion -/

/-- **Sharp radial projection Lipschitz bound on `ℝ⁴ \ {0}`:**
if `‖x‖₂² ≥ c > 0` and `‖y‖₂² ≥ c > 0`, then `‖x/‖x‖₂ - y/‖y‖₂‖₂ ≤ (1 / √c) ‖x - y‖₂`. -/
theorem radial_proj_norm4_le {x y : Fin 4 → ℝ} {c : ℝ} (hc : 0 < c)
    (hx : c ≤ sqNorm4 x) (hy : c ≤ sqNorm4 y) :
    norm4 (fun i => (norm4 x)⁻¹ * x i - (norm4 y)⁻¹ * y i) ≤
      (Real.sqrt c)⁻¹ * norm4 (fun i => x i - y i) := by
  have hnx : 0 < norm4 x := Real.sqrt_pos.mpr (hc.trans_le hx)
  have hny : 0 < norm4 y := Real.sqrt_pos.mpr (hc.trans_le hy)
  have hrc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hnx_ge : Real.sqrt c ≤ norm4 x := Real.sqrt_le_sqrt hx
  have hny_ge : Real.sqrt c ≤ norm4 y := Real.sqrt_le_sqrt hy
  have hprod_ge : c ≤ norm4 x * norm4 y := by
    have := mul_le_mul hnx_ge hny_ge hrc.le hnx.le
    rwa [← sq, Real.sq_sqrt hc.le] at this
  have hcs := dot4_le_norm4_mul x y
  -- Prove `c * ‖x̂ - ŷ‖² ≤ ‖x - y‖²` via exact identity
  have hkey :
      c * sqNorm4 (fun i => (norm4 x)⁻¹ * x i - (norm4 y)⁻¹ * y i) ≤
        sqNorm4 (fun i => x i - y i) := by
    have hunit_x : sqNorm4 (fun i => (norm4 x)⁻¹ * x i) = 1 := by
      have := norm4_smul (norm4 x)⁻¹ x
      rw [← norm4_sq, this, abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne', one_pow]
    have hunit_y : sqNorm4 (fun i => (norm4 y)⁻¹ * y i) = 1 := by
      have := norm4_smul (norm4 y)⁻¹ y
      rw [← norm4_sq, this, abs_of_pos (inv_pos.mpr hny), inv_mul_cancel₀ hny.ne', one_pow]
    set D := x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3
    have hhat_sq :
        sqNorm4 (fun i => (norm4 x)⁻¹ * x i - (norm4 y)⁻¹ * y i) =
          2 * (1 - D / (norm4 x * norm4 y)) := by
      have hexp :
          sqNorm4 (fun i => (norm4 x)⁻¹ * x i - (norm4 y)⁻¹ * y i) =
            sqNorm4 (fun i => (norm4 x)⁻¹ * x i) + sqNorm4 (fun i => (norm4 y)⁻¹ * y i) -
              2 * (D / (norm4 x * norm4 y)) := by
        unfold sqNorm4 D; field_simp [hnx.ne', hny.ne']; ring
      rw [hexp, hunit_x, hunit_y]; ring
    have hxy_sq :
        sqNorm4 (fun i => x i - y i) =
          (norm4 x - norm4 y) ^ 2 + 2 * (norm4 x * norm4 y) * (1 - D / (norm4 x * norm4 y)) := by
      have h1 : sqNorm4 (fun i => x i - y i) = sqNorm4 x + sqNorm4 y - 2 * D := by
        unfold sqNorm4 D; ring
      rw [h1, ← norm4_sq x, ← norm4_sq y]
      field_simp [hnx.ne', hny.ne']
      ring
    have h1sub : 0 ≤ 1 - D / (norm4 x * norm4 y) := by
      rw [sub_nonneg, div_le_one (mul_pos hnx hny)]
      exact hcs
    rw [hhat_sq, hxy_sq]
    nlinarith [sq_nonneg (norm4 x - norm4 y)]
  apply le_of_sq_le_sq _ (mul_nonneg (inv_nonneg.mpr hrc.le) (norm4_nonneg _))
  rw [norm4_sq, mul_pow, inv_pow, Real.sq_sqrt hc.le, norm4_sq]
  rw [inv_mul_eq_div, le_div_iff₀ hc]
  linarith

/-- **Sharp `1 / √c` polar-projection Lipschitz bound on `projSU2`:**
for `IsQuatMat M₁, M₂` with `0 < c ≤ quatNormSq M₁, quatNormSq M₂`,
  `qDist (projSU2 M₁ fb₁) (projSU2 M₂ fb₂) ≤ (Real.sqrt c)⁻¹ * qMatNorm (M₁ - M₂)`. -/
theorem projSU2_qDist_le_of_normSq_ge {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℂ} {c : ℝ}
    (hc : 0 < c) (h1 : c ≤ quatNormSq M₁) (h2 : c ≤ quatNormSq M₂) (fb₁ fb₂ : SU2Mat) :
    qDist (projSU2 M₁ fb₁) (projSU2 M₂ fb₂) ≤ (Real.sqrt c)⁻¹ * qMatNorm (M₁ - M₂) := by
  have hp1 : 0 < quatNormSq M₁ := hc.trans_le h1
  have hp2 : 0 < quatNormSq M₂ := hc.trans_le h2
  have hs1 : (su2ToS3 (projSU2 M₁ fb₁)).1 =
      fun i => (norm4 (quatCoords M₁))⁻¹ * quatCoords M₁ i := by
    unfold projSU2 norm4
    rw [dif_pos hp1]
    exact congrArg Subtype.val (su2ToS3Homeomorph.right_inv _)
  have hs2 : (su2ToS3 (projSU2 M₂ fb₂)).1 =
      fun i => (norm4 (quatCoords M₂))⁻¹ * quatCoords M₂ i := by
    unfold projSU2 norm4
    rw [dif_pos hp2]
    exact congrArg Subtype.val (su2ToS3Homeomorph.right_inv _)
  have hsub : quatCoords (M₁ - M₂) = fun i => quatCoords M₁ i - quatCoords M₂ i := by
    funext i
    fin_cases i <;> simp [quatCoords]
  have hqnorm : qMatNorm (M₁ - M₂) = norm4 (fun i => quatCoords M₁ i - quatCoords M₂ i) := by
    unfold qMatNorm quatNormSq norm4
    rw [hsub]
  rw [hqnorm]
  unfold qDist
  rw [hs1, hs2]
  exact radial_proj_norm4_le hc h1 h2

private theorem qMatNorm_add_le (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    qMatNorm (M + N) ≤ qMatNorm M + qMatNorm N := by
  have hadd : quatCoords (M + N) = fun i => quatCoords M i + quatCoords N i := by
    funext i; fin_cases i <;> simp [quatCoords]
  unfold qMatNorm quatNormSq
  rw [hadd]
  exact norm4_add_le (quatCoords M) (quatCoords N)

private theorem qMatNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    qMatNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, qMatNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold qMatNorm quatNormSq sqNorm4 quatCoords
    simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (qMatNorm_add_le _ _).trans (add_le_add le_rfl ih)

private theorem qMatNorm_smul_real (c : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    qMatNorm ((c : ℂ) • M) = |c| * qMatNorm M := by
  have hsmul : quatCoords ((c : ℂ) • M) = fun i => c * quatCoords M i := by
    funext i; fin_cases i <;> simp [quatCoords]
  unfold qMatNorm quatNormSq
  rw [hsmul]
  exact norm4_smul c (quatCoords M)

private theorem qMatNorm_su2_sub (A B : SU2Mat) :
    qMatNorm (A.val - B.val) = qDist A B := by
  have hsub : quatCoords (A.val - B.val) = fun i => (su2ToS3 A).1 i - (su2ToS3 B).1 i := by
    funext i; fin_cases i <;> simp [quatCoords, su2ToS3]
  unfold qMatNorm quatNormSq qDist norm4
  rw [hsub]

private theorem qMatNorm_zero : qMatNorm (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  unfold qMatNorm quatNormSq sqNorm4 quatCoords; simp

/-- **One-step local small-field `ℓ¹` Lipschitz bound for `apeSmearStep S α`:**
if `p0, p1, p2, p3` are injective, `0 ≤ α ≤ 1`, `0 < c`, and `U, V` both satisfy
`∀ e, c ≤ quatNormSq (apeStapleSumMat S α _ e)`, then
  `∑ e, qDist (apeSmearStep S α U e) (apeSmearStep S α V e)
     ≤ ((1 + 11 * α) / Real.sqrt c) * ∑ e, qDist (U e) (V e)`. -/
theorem apeSmearStep_l1_lipschitz_of_smallField {S : SpatialSlice}
    (h0 : Function.Injective S.p0) (h1 : Function.Injective S.p1)
    (h2 : Function.Injective S.p2) (h3 : Function.Injective S.p3)
    {α c : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hc : 0 < c)
    {U V : SpatialConfig S}
    (hU : ∀ e, c ≤ quatNormSq (apeStapleSumMat S α U e))
    (hV : ∀ e, c ≤ quatNormSq (apeStapleSumMat S α V e)) :
    ∑ e : S.Edge, qDist (apeSmearStep S α U e) (apeSmearStep S α V e) ≤
      ((1 + 11 * α) / Real.sqrt c) * ∑ e : S.Edge, qDist (U e) (V e) := by
  have hstep_e : ∀ e : S.Edge,
      qDist (apeSmearStep S α U e) (apeSmearStep S α V e) ≤
        (Real.sqrt c)⁻¹ * qMatNorm (apeStapleSumMat S α U e - apeStapleSumMat S α V e) :=
    fun e => projSU2_qDist_le_of_normSq_ge hc (hU e) (hV e) (U e) (V e)
  have hmat_e : ∀ e : S.Edge,
      qMatNorm (apeStapleSumMat S α U e - apeStapleSumMat S α V e) ≤
        (1 - α) * qDist (U e) (V e) +
          α * ∑ p : S.Plaq, qMatNorm (plaqStapleMat S U e p - plaqStapleMat S V e p) := by
    intro e
    have hdiff : apeStapleSumMat S α U e - apeStapleSumMat S α V e =
        ((1 - α : ℝ) : ℂ) • (U e).val - ((1 - α : ℝ) : ℂ) • (V e).val +
        ((α : ℂ) • ∑ p : S.Plaq, (plaqStapleMat S U e p - plaqStapleMat S V e p)) := by
      unfold apeStapleSumMat
      rw [Finset.sum_sub_distrib, smul_sub]
      abel
    rw [hdiff, ← smul_sub]
    calc qMatNorm (((1 - α : ℝ) : ℂ) • ((U e).val - (V e).val) +
            (α : ℂ) • ∑ p : S.Plaq, (plaqStapleMat S U e p - plaqStapleMat S V e p))
        ≤ qMatNorm (((1 - α : ℝ) : ℂ) • ((U e).val - (V e).val)) +
          qMatNorm ((α : ℂ) • ∑ p : S.Plaq, (plaqStapleMat S U e p - plaqStapleMat S V e p)) :=
          qMatNorm_add_le _ _
      _ = (1 - α) * qDist (U e) (V e) +
          α * qMatNorm (∑ p : S.Plaq, (plaqStapleMat S U e p - plaqStapleMat S V e p)) := by
          rw [qMatNorm_smul_real, qMatNorm_smul_real, qMatNorm_su2_sub,
            abs_of_nonneg (sub_nonneg.mpr hα1), abs_of_nonneg hα0]
      _ ≤ (1 - α) * qDist (U e) (V e) +
          α * ∑ p : S.Plaq, qMatNorm (plaqStapleMat S U e p - plaqStapleMat S V e p) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (qMatNorm_sum_le _ _) hα0)
  -- Sum the staple differences over all `(e, p)` and swap the finite sums
  have hstaple_sum :
      ∑ e : S.Edge, ∑ p : S.Plaq, qMatNorm (plaqStapleMat S U e p - plaqStapleMat S V e p) ≤
        12 * ∑ e : S.Edge, qDist (U e) (V e) := by
    rw [Finset.sum_comm]
    have hp_bound : ∀ p : S.Plaq,
        ∑ e : S.Edge, qMatNorm (plaqStapleMat S U e p - plaqStapleMat S V e p) ≤
          3 * (qDist (U (S.p0 p)) (V (S.p0 p)) + qDist (U (S.p1 p)) (V (S.p1 p)) +
            qDist (U (S.p2 p)) (V (S.p2 p)) + qDist (U (S.p3 p)) (V (S.p3 p))) := by
      intro p
      have hterm : ∀ e : S.Edge,
          qMatNorm (plaqStapleMat S U e p - plaqStapleMat S V e p) ≤
            (if S.p0 p = e then
              qDist (U (S.p3 p)) (V (S.p3 p)) + qDist (U (S.p2 p)) (V (S.p2 p)) + qDist (U (S.p1 p)) (V (S.p1 p)) else 0) +
            (if S.p1 p = e then
              qDist (U (S.p0 p)) (V (S.p0 p)) + qDist (U (S.p3 p)) (V (S.p3 p)) + qDist (U (S.p2 p)) (V (S.p2 p)) else 0) +
            (if S.p2 p = e then
              qDist (U (S.p3 p)) (V (S.p3 p)) + qDist (U (S.p0 p)) (V (S.p0 p)) + qDist (U (S.p1 p)) (V (S.p1 p)) else 0) +
            (if S.p3 p = e then
              qDist (U (S.p0 p)) (V (S.p0 p)) + qDist (U (S.p1 p)) (V (S.p1 p)) + qDist (U (S.p2 p)) (V (S.p2 p)) else 0) := by
        intro e
        unfold plaqStapleMat
        have hsplit :
            ((if S.p0 p = e then (U (S.p3 p) * U (S.p2 p) * (U (S.p1 p))⁻¹).val else 0) +
             (if S.p1 p = e then ((U (S.p0 p))⁻¹ * U (S.p3 p) * U (S.p2 p)).val else 0) +
             (if S.p2 p = e then ((U (S.p3 p))⁻¹ * U (S.p0 p) * U (S.p1 p)).val else 0) +
             (if S.p3 p = e then (U (S.p0 p) * U (S.p1 p) * (U (S.p2 p))⁻¹).val else 0)) -
            ((if S.p0 p = e then (V (S.p3 p) * V (S.p2 p) * (V (S.p1 p))⁻¹).val else 0) +
             (if S.p1 p = e then ((V (S.p0 p))⁻¹ * V (S.p3 p) * V (S.p2 p)).val else 0) +
             (if S.p2 p = e then ((V (S.p3 p))⁻¹ * V (S.p0 p) * V (S.p1 p)).val else 0) +
             (if S.p3 p = e then (V (S.p0 p) * V (S.p1 p) * (V (S.p2 p))⁻¹).val else 0)) =
            ((if S.p0 p = e then (U (S.p3 p) * U (S.p2 p) * (U (S.p1 p))⁻¹).val - (V (S.p3 p) * V (S.p2 p) * (V (S.p1 p))⁻¹).val else 0) +
             (if S.p1 p = e then ((U (S.p0 p))⁻¹ * U (S.p3 p) * U (S.p2 p)).val - ((V (S.p0 p))⁻¹ * V (S.p3 p) * V (S.p2 p)).val else 0)) +
            ((if S.p2 p = e then ((U (S.p3 p))⁻¹ * U (S.p0 p) * U (S.p1 p)).val - ((V (S.p3 p))⁻¹ * V (S.p0 p) * V (S.p1 p)).val else 0) +
             (if S.p3 p = e then (U (S.p0 p) * U (S.p1 p) * (U (S.p2 p))⁻¹).val - (V (S.p0 p) * V (S.p1 p) * (V (S.p2 p))⁻¹).val else 0)) := by
          split_ifs <;> abel
        rw [hsplit]
        have hb0 : qMatNorm (if S.p0 p = e then (U (S.p3 p) * U (S.p2 p) * (U (S.p1 p))⁻¹).val - (V (S.p3 p) * V (S.p2 p) * (V (S.p1 p))⁻¹).val else 0) ≤
            if S.p0 p = e then qDist (U (S.p3 p)) (V (S.p3 p)) + qDist (U (S.p2 p)) (V (S.p2 p)) + qDist (U (S.p1 p)) (V (S.p1 p)) else 0 := by
          split_ifs
          · rw [qMatNorm_su2_sub]; simpa only [qDist_inv] using qDist_mul3_le (U (S.p3 p)) (U (S.p2 p)) (U (S.p1 p))⁻¹ (V (S.p3 p)) (V (S.p2 p)) (V (S.p1 p))⁻¹
          · rw [qMatNorm_zero]
        have hb1 : qMatNorm (if S.p1 p = e then ((U (S.p0 p))⁻¹ * U (S.p3 p) * U (S.p2 p)).val - ((V (S.p0 p))⁻¹ * V (S.p3 p) * V (S.p2 p)).val else 0) ≤
            if S.p1 p = e then qDist (U (S.p0 p)) (V (S.p0 p)) + qDist (U (S.p3 p)) (V (S.p3 p)) + qDist (U (S.p2 p)) (V (S.p2 p)) else 0 := by
          split_ifs
          · rw [qMatNorm_su2_sub]; simpa only [qDist_inv] using qDist_mul3_le (U (S.p0 p))⁻¹ (U (S.p3 p)) (U (S.p2 p)) (V (S.p0 p))⁻¹ (V (S.p3 p)) (V (S.p2 p))
          · rw [qMatNorm_zero]
        have hb2 : qMatNorm (if S.p2 p = e then ((U (S.p3 p))⁻¹ * U (S.p0 p) * U (S.p1 p)).val - ((V (S.p3 p))⁻¹ * V (S.p0 p) * V (S.p1 p)).val else 0) ≤
            if S.p2 p = e then qDist (U (S.p3 p)) (V (S.p3 p)) + qDist (U (S.p0 p)) (V (S.p0 p)) + qDist (U (S.p1 p)) (V (S.p1 p)) else 0 := by
          split_ifs
          · rw [qMatNorm_su2_sub]; simpa only [qDist_inv] using qDist_mul3_le (U (S.p3 p))⁻¹ (U (S.p0 p)) (U (S.p1 p)) (V (S.p3 p))⁻¹ (V (S.p0 p)) (V (S.p1 p))
          · rw [qMatNorm_zero]
        have hb3 : qMatNorm (if S.p3 p = e then (U (S.p0 p) * U (S.p1 p) * (U (S.p2 p))⁻¹).val - (V (S.p0 p) * V (S.p1 p) * (V (S.p2 p))⁻¹).val else 0) ≤
            if S.p3 p = e then qDist (U (S.p0 p)) (V (S.p0 p)) + qDist (U (S.p1 p)) (V (S.p1 p)) + qDist (U (S.p2 p)) (V (S.p2 p)) else 0 := by
          split_ifs
          · rw [qMatNorm_su2_sub]; simpa only [qDist_inv] using qDist_mul3_le (U (S.p0 p)) (U (S.p1 p)) (U (S.p2 p))⁻¹ (V (S.p0 p)) (V (S.p1 p)) (V (S.p2 p))⁻¹
          · rw [qMatNorm_zero]
        refine ((qMatNorm_add_le _ _).trans (add_le_add (qMatNorm_add_le _ _) (qMatNorm_add_le _ _))).trans ?_
        linarith
      calc ∑ e : S.Edge, qMatNorm (plaqStapleMat S U e p - plaqStapleMat S V e p)
          ≤ ∑ e : S.Edge, _ := Finset.sum_le_sum fun e _ => hterm e
        _ = (qDist (U (S.p3 p)) (V (S.p3 p)) + qDist (U (S.p2 p)) (V (S.p2 p)) + qDist (U (S.p1 p)) (V (S.p1 p))) +
            (qDist (U (S.p0 p)) (V (S.p0 p)) + qDist (U (S.p3 p)) (V (S.p3 p)) + qDist (U (S.p2 p)) (V (S.p2 p))) +
            (qDist (U (S.p3 p)) (V (S.p3 p)) + qDist (U (S.p0 p)) (V (S.p0 p)) + qDist (U (S.p1 p)) (V (S.p1 p))) +
            (qDist (U (S.p0 p)) (V (S.p0 p)) + qDist (U (S.p1 p)) (V (S.p1 p)) + qDist (U (S.p2 p)) (V (S.p2 p))) := by
            simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        _ = 3 * (qDist (U (S.p0 p)) (V (S.p0 p)) + qDist (U (S.p1 p)) (V (S.p1 p)) +
            qDist (U (S.p2 p)) (V (S.p2 p)) + qDist (U (S.p3 p)) (V (S.p3 p))) := by ring
    calc ∑ p : S.Plaq, ∑ e : S.Edge, qMatNorm (plaqStapleMat S U e p - plaqStapleMat S V e p)
        ≤ ∑ p : S.Plaq, 3 * (qDist (U (S.p0 p)) (V (S.p0 p)) + qDist (U (S.p1 p)) (V (S.p1 p)) +
            qDist (U (S.p2 p)) (V (S.p2 p)) + qDist (U (S.p3 p)) (V (S.p3 p))) :=
          Finset.sum_le_sum fun p _ => hp_bound p
      _ = 3 * ((∑ p : S.Plaq, qDist (U (S.p0 p)) (V (S.p0 p))) +
               (∑ p : S.Plaq, qDist (U (S.p1 p)) (V (S.p1 p))) +
               (∑ p : S.Plaq, qDist (U (S.p2 p)) (V (S.p2 p))) +
               (∑ p : S.Plaq, qDist (U (S.p3 p)) (V (S.p3 p)))) := by
          rw [← Finset.mul_sum]; simp only [Finset.sum_add_distrib]
      _ ≤ 12 * ∑ e : S.Edge, qDist (U e) (V e) := by
          have hg : ∀ e, 0 ≤ qDist (U e) (V e) := fun e => qDist_nonneg _ _
          linarith [sum_comp_le_of_injective S.p0 h0 _ hg,
            sum_comp_le_of_injective S.p1 h1 _ hg,
            sum_comp_le_of_injective S.p2 h2 _ hg,
            sum_comp_le_of_injective S.p3 h3 _ hg]
  calc ∑ e : S.Edge, qDist (apeSmearStep S α U e) (apeSmearStep S α V e)
      ≤ ∑ e : S.Edge, (Real.sqrt c)⁻¹ * qMatNorm (apeStapleSumMat S α U e - apeStapleSumMat S α V e) :=
        Finset.sum_le_sum fun e _ => hstep_e e
    _ = (Real.sqrt c)⁻¹ * ∑ e : S.Edge, qMatNorm (apeStapleSumMat S α U e - apeStapleSumMat S α V e) := by
        rw [← Finset.mul_sum]
    _ ≤ (Real.sqrt c)⁻¹ * ∑ e : S.Edge, ((1 - α) * qDist (U e) (V e) +
          α * ∑ p : S.Plaq, qMatNorm (plaqStapleMat S U e p - plaqStapleMat S V e p)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => hmat_e e) (inv_nonneg.mpr (Real.sqrt_nonneg c))
    _ = (Real.sqrt c)⁻¹ * ((1 - α) * (∑ e : S.Edge, qDist (U e) (V e)) +
          α * ∑ e : S.Edge, ∑ p : S.Plaq, qMatNorm (plaqStapleMat S U e p - plaqStapleMat S V e p)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (Real.sqrt c)⁻¹ * ((1 - α) * (∑ e : S.Edge, qDist (U e) (V e)) +
          α * (12 * ∑ e : S.Edge, qDist (U e) (V e))) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hstaple_sum hα0))
          (inv_nonneg.mpr (Real.sqrt_nonneg c))
    _ = ((1 + 11 * α) / Real.sqrt c) * ∑ e : S.Edge, qDist (U e) (V e) := by
        rw [div_eq_mul_inv]; ring

/-- **Recursive `n`-step local small-field `ℓ¹` Lipschitz bound for `apeSmear S α n`.** -/
theorem apeSmear_l1_lipschitz_of_smallField {S : SpatialSlice}
    (h0 : Function.Injective S.p0) (h1 : Function.Injective S.p1)
    (h2 : Function.Injective S.p2) (h3 : Function.Injective S.p3)
    {α c : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hc : 0 < c) (n : ℕ)
    {U V : SpatialConfig S}
    (hU : ∀ k < n, ∀ e, c ≤ quatNormSq (apeStapleSumMat S α (apeSmear S α k U) e))
    (hV : ∀ k < n, ∀ e, c ≤ quatNormSq (apeStapleSumMat S α (apeSmear S α k V) e)) :
    ∑ e : S.Edge, qDist (apeSmear S α n U e) (apeSmear S α n V e) ≤
      ((1 + 11 * α) / Real.sqrt c) ^ n * ∑ e : S.Edge, qDist (U e) (V e) := by
  induction n with
  | zero =>
    simp [apeSmear]
  | succ k ih =>
    have hstep := apeSmearStep_l1_lipschitz_of_smallField h0 h1 h2 h3 hα0 hα1 hc
      (hU k (Nat.lt_succ_self k)) (hV k (Nat.lt_succ_self k))
    have hprev := ih (fun j hj => hU j (Nat.lt_trans hj (Nat.lt_succ_self k)))
      (fun j hj => hV j (Nat.lt_trans hj (Nat.lt_succ_self k)))
    have hfac : 0 ≤ (1 + 11 * α) / Real.sqrt c := by positivity
    have hiter : ∀ W, apeSmear S α (k + 1) W = apeSmearStep S α (apeSmear S α k W) :=
      fun W => Function.iterate_succ_apply' (apeSmearStep S α) k W
    rw [hiter U, hiter V]
    calc ∑ e : S.Edge, qDist (apeSmearStep S α (apeSmear S α k U) e)
            (apeSmearStep S α (apeSmear S α k V) e)
        ≤ ((1 + 11 * α) / Real.sqrt c) *
            ∑ e : S.Edge, qDist (apeSmear S α k U e) (apeSmear S α k V e) := hstep
      _ ≤ ((1 + 11 * α) / Real.sqrt c) *
            (((1 + 11 * α) / Real.sqrt c) ^ k * ∑ e : S.Edge, qDist (U e) (V e)) :=
          mul_le_mul_of_nonneg_left hprev hfac
      _ = ((1 + 11 * α) / Real.sqrt c) ^ (k + 1) * ∑ e : S.Edge, qDist (U e) (V e) := by
          rw [pow_succ', mul_assoc]

/-- **Recursive `n`-step small-field link-Lipschitz bound for `smearedSpatialPlaqSumObs`:**
explicitly records `L_lip(n)² = 16 * |S.Edge| * ((1 + 11 α) / √c)^(2n)`. -/
theorem smearedPlaqSum_link_lipschitz_of_smallField {S : SpatialSlice}
    (h0 : Function.Injective S.p0) (h1 : Function.Injective S.p1)
    (h2 : Function.Injective S.p2) (h3 : Function.Injective S.p3)
    {α c : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hc : 0 < c) (n : ℕ)
    {U V : SpatialConfig S}
    (hU : ∀ k < n, ∀ e, c ≤ quatNormSq (apeStapleSumMat S α (apeSmear S α k U) e))
    (hV : ∀ k < n, ∀ e, c ≤ quatNormSq (apeStapleSumMat S α (apeSmear S α k V) e)) :
    (smearedSpatialPlaqSumObs S α n U - smearedSpatialPlaqSumObs S α n V) ^ 2 ≤
      (16 * (Fintype.card S.Edge : ℝ) * ((1 + 11 * α) / Real.sqrt c) ^ (2 * n)) *
        ∑ e : S.Edge, sqNorm4 (fun i => (su2ToS3 (U e)).1 i - (su2ToS3 (V e)).1 i) := by
  have hobs : ∀ W, smearedSpatialPlaqSumObs S α n W = spatialWilsonAction S (apeSmear S α n W) :=
    fun _ => rfl
  rw [hobs U, hobs V]
  have h1 := (abs_spatialWilsonAction_sub_le h0 h1 h2 h3 _ _).trans
    (mul_le_mul_of_nonneg_left
      (apeSmear_l1_lipschitz_of_smallField h0 h1 h2 h3 hα0 hα1 hc n hU hV) (by norm_num))
  have hcs :
      (∑ e : S.Edge, qDist (U e) (V e)) ^ 2 ≤
        (Fintype.card S.Edge : ℝ) * ∑ e : S.Edge, qDist (U e) (V e) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset S.Edge))
      (f := fun e => qDist (U e) (V e))
    simpa only [Finset.card_univ] using h
  have hsq : (spatialWilsonAction S (apeSmear S α n U) -
        spatialWilsonAction S (apeSmear S α n V)) ^ 2 ≤
      (4 * (((1 + 11 * α) / Real.sqrt c) ^ n * ∑ e : S.Edge, qDist (U e) (V e))) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hpow : (((1 + 11 * α) / Real.sqrt c) ^ n) ^ 2 =
      ((1 + 11 * α) / Real.sqrt c) ^ (2 * n) := by
    rw [← pow_mul, mul_comm n 2]
  calc (spatialWilsonAction S (apeSmear S α n U) -
          spatialWilsonAction S (apeSmear S α n V)) ^ 2
      ≤ 16 * ((1 + 11 * α) / Real.sqrt c) ^ (2 * n) * (∑ e : S.Edge, qDist (U e) (V e)) ^ 2 := by
        rw [← hpow]; linarith
    _ ≤ 16 * ((1 + 11 * α) / Real.sqrt c) ^ (2 * n) *
          ((Fintype.card S.Edge : ℝ) * ∑ e : S.Edge, qDist (U e) (V e) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (16 * (Fintype.card S.Edge : ℝ) * ((1 + 11 * α) / Real.sqrt c) ^ (2 * n)) *
          ∑ e : S.Edge, sqNorm4 (fun i => (su2ToS3 (U e)).1 i - (su2ToS3 (V e)).1 i) := by
        simp_rw [qDist_sq]; ring

#print axioms qDist_mul_left
#print axioms qDist_mul_right
#print axioms qDist_inv
#print axioms barePlaqSum_link_lipschitz
#print axioms barePlaqSum_oneStepDirichletEnergy_le
#print axioms radial_proj_norm4_le
#print axioms projSU2_qDist_le_of_normSq_ge
#print axioms apeSmearStep_l1_lipschitz_of_smallField
#print axioms apeSmear_l1_lipschitz_of_smallField
#print axioms smearedPlaqSum_link_lipschitz_of_smallField

end MathIR.YM.SU2WilsonSmearedLinkLipschitz
