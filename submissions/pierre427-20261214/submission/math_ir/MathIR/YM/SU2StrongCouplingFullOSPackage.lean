import MathIR.YM.SU2ContinuumCrosswordBridge
import MathIR.YM.ContinuumBernsteinWidderSpectralBridge
import MathIR.YM.WilsonHeatSurvival

/-!
  MathIR/YM/SU2StrongCouplingFullOSPackage.lean
  ---------------------------------------------
  Toolchain: Lean 4.32.0 + targeted Mathlib submodules (zero `sorry`, standard axioms only).

  Crossword Round 2 **100% zero-hypothesis unified strong-coupling OS + all-lag positive survival
  + complete monotonicity / Bernstein–Widder uniqueness + spectral gap + Hamiltonian form gap
  package** on `0 < β < 1 / 7`:

  1. **All-`β > 0` Volume-Uniform Positive-Lag Survival in `MathIR` (`mathirPlaqLagRate`,
     `barePlaq_lag1_survival_uniform`, `barePlaq_allLag_survival_uniform`):**
     Adapts the `γ = min β 1` heat-channel survival bound (`WilsonHeatSurvival` +
     `SU2WilsonKLSusceptibility.corr_pow_lower_of_first_ratio`) with S4 Wave 2's volume-uniform
     plaquette variance floor `projectedPivotRadius β ^ 2 / 2 ≤ ‖v‖²` to prove unconditionally
     for EVERY `2 ≤ L`, EVERY `0 < β`, EVERY `E : PrincipalEigenpair (spatialTorus3D L) β`,
     EVERY plaquette `p`, and EVERY lag `n : ℕ`:
       `0 < mathirPlaqLagRate β ^ n * (projectedPivotRadius β ^ 2 / 2)
          ≤ corr (spatialTorus3D L) E (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 p) n`.

  2. **Complete Monotonicity of Centered Transfer Correlators (`isCompletelyMonotone_corr`,
     `isCompletelyMonotone_of_tendsto`, `isCompletelyMonotone_one_add`):**
     For every `SpatialSlice S`, `0 ≤ β`, `E : PrincipalEigenpair S β`, and `v ⊥ ψ₀`, proves
     `IsCompletelyMonotone (corr S E v)` via the exact spectral representation
     `corr_succ_eq_spectral`, and proves preservation under pointwise limits and adding the
     vacuum constant `1`.

  3. **Unified 100% Zero-Hypothesis Strong-Coupling Package (`strongCoupling_full_os_package`):**
     For EVERY `0 < β < 1 / 7` (with ZERO external hypotheses!), with `M_lat := -Real.log (7 * β) > 0`
     and vacuum-shifted bare-plaquette correlator `S_full k t := 1 + corr (T³_{k+3}) (E k) (v k) t`:
     - Extracts a strictly increasing subsequence `φ : ℕ → ℕ` and limit `S_full_cont : ℕ → ℝ`
       with `Tendsto (fun j => S_full (φ j) t) atTop (𝓝 (S_full_cont t))` for all `t : ℕ`;
     - **Exponential decay:** `∀ t : ℕ, |S_full_cont t - 1| ≤ Real.exp (-M_lat * (t : ℝ))`;
     - **Strict all-lag positive survival (ruling out `T|_{Ω⊥} = 0`):**
       `∀ t : ℕ, 0 < mathirPlaqLagRate β ^ t * (projectedPivotRadius β ^ 2 / 2) ∧
         mathirPlaqLagRate β ^ t * (projectedPivotRadius β ^ 2 / 2) ≤ S_full_cont t - 1`;
     - **Complete monotonicity + Bernstein–Widder weak moment convergence + uniqueness:**
       `IsCompletelyMonotone S_full_cont`,
       `∀ m, Tendsto (fun N => ∫ x, x ^ m ∂(bernsteinMeasure S_full_cont N)) atTop (𝓝 (S_full_cont m))`,
       and any two finite Borel measures `ν₁, ν₂` on `[0, ∞)` representing `S_full_cont` have
       identical Laplace correlators `laplaceCorr ν₁ t = laplaceCorr ν₂ t` for all `t ≥ 0`;
     - **Spectral gap + strictly positive excited weight (`dim ≥ 2`) + OS semigroup contraction
       + Hamiltonian form gap:** for ANY finite Borel spectral measure `ν` on `[0, ∞)`
       representing `S_full_cont` with `vacMass ν = 1`:
       `ν (Set.Ioo 0 M_lat) = 0`, `0 < ν (Set.Ici M_lat)`,
       `‖osSemigroup ν hsupp t ht f‖ ≤ Real.exp (-M_lat * t) * ‖f‖` for `f ⊥ osVacuum ν`,
       and `M_lat * ‖f‖ ^ 2 ≤ osHamiltonianForm ν f` for `f ⊥ osVacuum ν ∩ D_form(H)`.

  `what_it_does_not_establish`:
  - Holds at fixed strong coupling `0 < β < 1 / 7` in lattice units (`a = 1`, `L → ∞`),
    not in the weak-coupling continuum limit `β → ∞`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

open scoped BigOperators RealInnerProductSpace
open Filter Topology MeasureTheory Set
open MathIR.Bridge.CompactGroupOSInstantiation (SU2Mat)
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.YM.ResamplingTransferComparator
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap
  (canonicalPrincipalEigenpair canonicalPrincipalEigenpair_gaugeInvariant)
open MathIR.YM.SU2WilsonKLSusceptibility
  (centeredMark centeredMark_orth corr corr_zero corr_succ_eq_spectral corr_pow_lower_of_first_ratio
   weight rate)
open MathIR.YM.SU2WilsonSmearedPlaquetteDirichlet
open MathIR.YM.SU2WilsonLocalDirichletUniform
open MathIR.YM.SU2WilsonProjectedWindingStrip (projectedStapleConstant)
open MathIR.YM.SU2WilsonProjectedPivotVariance
open MathIR.YM.SU2WilsonPlaquetteVarianceFloor
open MathIR.YM.GroundedMassGapTop
open MathIR.YM.OSContinuousSemigroupAndTightness
open MathIR.YM.ContinuumOSHamiltonianAndSpectralGap
open MathIR.YM.ContinuumBernsteinWidderSpectralBridge
open MathIR.YM.SU2ContinuumCrosswordBridge
open MathIR.YM.WilsonTimeMomentCertificate
open private osKernelPairing_hasSum_mul_exp_rankOne from MathIR.YM.OsterwalderSeilerReflectionPositivityBridge
open private quaternionCoordMul_su2 quaternionCoordMul from MathIR.YM.WilsonTimeMomentCertificate

namespace MathIR.YM.SU2StrongCouplingFullOSPackage

/-! ## 1. All-`β > 0` volume-uniform positive-lag survival in `MathIR` -/

section HeatChannelMathIR

private theorem shiftPos {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) {x y z : ℝ}
    (hx : HasSum (fun i => a i / (i.factorial : ℝ)) x)
    (hy : HasSum (fun i => a (i + 1) / (i.factorial : ℝ)) y)
    (hz : HasSum (fun i => a (i + 2) / (i.factorial : ℝ)) z)
    {t : ℝ} (ht : t ≤ 1) : t * y ≤ x + t ^ 2 * z := by
  have H := (hasSum_nat_add_iff' 2).mpr hx
  have G := (hasSum_nat_add_iff' 1).mpr hy
  have hh : t * (y - a 1) ≤ x - (a 0 + a 1) + t ^ 2 * z := by
    simp [Finset.sum_range_succ] at H G
    refine hasSum_le (fun i => ?_) (G.mul_left t) (H.add (hz.mul_left (t ^ 2)))
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hi := Nat.cast_nonneg (α := ℝ) i
    have hp : (0 : ℝ) < i.factorial := by positivity
    field_simp
    have hsq : t * ((i : ℝ) + 1 + 1) ≤ 1 + t ^ 2 * ((i : ℝ) + 1) * ((i : ℝ) + 1 + 1) := by
      nlinarith [sq_nonneg (t * ((i : ℝ) + 2) - 2), mul_nonneg (sq_nonneg t) hi,
        sq_nonneg (t * (i : ℝ))]
    linarith only [mul_le_mul_of_nonneg_left hsq (ha (i + 1 + 1))]
  nlinarith [ha 0, ha 1]

variable {S : SpatialSlice} {β : ℝ}
local notation "V" => BoundedMeasurableObs (SpatialConfig S)
local notation "ip" => l2Inner (sliceHaar S)

def qPos (E : PrincipalEigenpair S β) (f : V) : ℝ :=
  ip f (transferOpNorm E f)

private theorem channelPos (E : PrincipalEigenpair S β) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγβ : γ ≤ β)
    (f : V) (p : S.Edge × Fin 4) {t : ℝ} (ht : t ≤ 1) :
    let B := linkCoordObs S p
    t * (γ * qPos E (f * B)) ≤ qPos E f + t ^ 2 * (γ ^ 2 * qPos E (f * B * B)) := by
  intro B
  let A := fun i => linkCoordObs S ((coordEquiv S).symm i)
  let c := fun i => β - (if i = coordEquiv S p then γ else 0)
  let K := boltzmannKernelBM (negHalfSpatialObs S β) c A
  have pos : IsReflectionPositive (sliceHaar S) K :=
    osterwalder_seiler_boltzmann_reflection_positive _ _ c
      (fun i => by unfold c; split <;> linarith) A
  let a := fun i : ℕ =>
    E.r0⁻¹ * γ ^ i * osKernelPairing (sliceHaar S) K ⇑(f * B.pow i) ⇑(f * B.pow i)
  have he : (fun x y => K x y * Real.exp (γ * B x * B y)) = wilsonTransferKernelBM S β := by
    funext x y
    change boltzmannKernel _ c (fun i => A i) x y * _ = wilsonTransferKernel S β x y
    rw [wilsonTransferKernel_eq_boltzmann]
    unfold boltzmannKernel
    rw [← Real.exp_add]
    congr 1
    simp only [c, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, A, Equiv.symm_apply_apply, B]
    ring
  have sum (k : ℕ) (g : V) (hg : ∀ x, g x = f x * B x ^ k) :
      HasSum (fun i => a (i + k) / (i.factorial : ℝ)) (γ ^ k * qPos E g) := by
    have u := ((osKernelPairing_hasSum_mul_exp_rankOne (sliceHaar S) K γ B g).mul_left E.r0⁻¹).mul_left (γ ^ k)
    rw [he] at u
    unfold qPos
    change HasSum _ (γ ^ k * ip g (E.r0⁻¹ • transferOp S β g))
    rw [l2Inner_smul_right, transferOp, l2Inner_kernelOp_eq_osKernelPairing]
    refine u.congr_fun fun i => ?_
    have e : (fun x => g x * B x ^ i) = ⇑(f * B.pow (i + k)) := by
      funext x
      change g x * _ = f x * (B x) ^ (i + k)
      rw [hg, pow_add]; ring
    simp only [e, a, pow_add]
    ring
  have h0 := sum 0 f (by simp)
  simp only [pow_zero, one_mul, Nat.add_zero] at h0
  have h1 := sum 1 (f * B) (fun x => by rw [pow_one]; rfl)
  simp only [pow_one] at h1
  have h2 := sum 2 (f * B * B) (fun x => by rw [sq, ← mul_assoc]; rfl)
  exact shiftPos (a := a)
    (fun i => mul_nonneg (mul_nonneg (inv_pos.mpr E.r0_pos).le (pow_nonneg hγ0 i))
      (pos (f * B.pow i)))
    h0 h1 h2 ht

private theorem dropPos (f : V) (p : S.Edge × Fin 4) :
    ip (f * linkCoordObs S p) (f * linkCoordObs S p) ≤ ip f f := by
  rw [l2Inner_self_eq_l2NormSq, l2Inner_self_eq_l2NormSq]
  refine integral_mono (((f * linkCoordObs S p).pow 2).integrable _) ((f.pow 2).integrable _) ?_
  intro x
  change (f x * linkCoordObs S p x) ^ 2 ≤ (f x) ^ 2
  rw [mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _)
    ((sq_le_one_iff_abs_le_one _).mpr (abs_su2Coord_le_one _ _))

private theorem qPos_le (E : PrincipalEigenpair S β) (f : V) : qPos E f ≤ ip f f := by
  refine (le_abs_self _).trans ((abs_l2Inner_le _ _ _).trans ?_)
  rw [l2Inner_self_eq_l2NormSq, ← l2Norm_sq, sq]
  exact mul_le_mul_of_nonneg_left (transferOpNorm_l2_contraction E f) (l2Norm_nonneg _ _)

/-- Parameterized contraction step `γ r² / 4` for `γ = min β 1 ∈ (0, 1]`. -/
def shrinkPos (γ r : ℝ) : ℝ := γ * r ^ 2 / 4

/-- Four-edge readout threshold for `γ = min β 1 ∈ (0, 1]`. -/
def thresholdPos (γ s : ℝ) : ℝ :=
  shrinkPos γ (shrinkPos γ (shrinkPos γ (shrinkPos γ (s ^ 2))))

theorem shrinkPos_pos {γ r : ℝ} (hγ : 0 < γ) (hr : 0 < r) : 0 < shrinkPos γ r := by
  unfold shrinkPos; positivity

theorem shrinkPos_mem_Ioc {γ r : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    shrinkPos γ r ∈ Set.Ioc (0 : ℝ) 1 := by
  refine ⟨shrinkPos_pos hγ0 hr.1, ?_⟩
  unfold shrinkPos
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
  nlinarith [mul_le_mul_of_nonneg_right hγ1 (sq_nonneg r)]

theorem thresholdPos_pos {γ s : ℝ} (hγ : 0 < γ) (hs : 0 < s) : 0 < thresholdPos γ s := by
  unfold thresholdPos
  exact shrinkPos_pos hγ (shrinkPos_pos hγ (shrinkPos_pos hγ (shrinkPos_pos hγ (pow_pos hs 2))))

private theorem stepPos (E : PrincipalEigenpair S β) {γ r : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hγβ : γ ≤ β) (hr : r ∈ Set.Ioc (0 : ℝ) 1)
    (p : S.Edge × Fin 4) (f : V) (hf : ip f f ≤ 1) (hq : qPos E f ≤ shrinkPos γ r) :
    qPos E (f * linkCoordObs S p) ≤ r := by
  have h := channelPos E hγ0.le hγβ f p (show r / 2 ≤ 1 by linarith [hr.2])
  have h' := (qPos_le E _).trans ((dropPos (f * linkCoordObs S p) p).trans ((dropPos f p).trans hf))
  have hγ2 : γ ^ 2 ≤ γ := by nlinarith
  have hden : 0 < (r / 2) * γ := mul_pos (half_pos hr.1) hγ0
  apply le_of_mul_le_mul_left _ hden
  unfold shrinkPos at hq
  dsimp only at h
  have h2 : (r / 2) ^ 2 * (γ ^ 2 * qPos E (f * linkCoordObs S p * linkCoordObs S p)) ≤
      γ * r ^ 2 / 4 := by
    have hq1 : γ ^ 2 * qPos E (f * linkCoordObs S p * linkCoordObs S p) ≤ γ := by
      calc γ ^ 2 * qPos E (f * linkCoordObs S p * linkCoordObs S p)
          ≤ γ ^ 2 * 1 := mul_le_mul_of_nonneg_left h' (sq_nonneg γ)
        _ = γ ^ 2 := mul_one _
        _ ≤ γ := hγ2
    have hr2 : 0 ≤ (r / 2) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hq1 hr2]
  nlinarith

private def ReadPos (E : PrincipalEigenpair S β) (r b : ℝ) (w : SpatialConfig S → ℝ) : Prop :=
  ∃ W : V, (∀ x, W x = w x) ∧ ∀ f : V, ip f f ≤ 1 → qPos E f ≤ r →
    |ip (f * W) E.ψ0| ≤ b

private theorem plusPos (E : PrincipalEigenpair S β) {r b c : ℝ} {u v : SpatialConfig S → ℝ}
    (h : ReadPos E r b u) (k : ReadPos E r c v) :
    ReadPos E r (b + c) (fun x => u x + v x) := by
  obtain ⟨U, hu, a⟩ := h
  obtain ⟨W, hw, d⟩ := k
  refine ⟨U + W, fun x => congrArg₂ (· + ·) (hu x) (hw x), fun f hf hq => ?_⟩
  rw [show f * (U + W) = f * U + f * W by ext x; exact mul_add (f x) (U x) (W x),
    l2Inner_add_left]
  exact (abs_add_le _ _).trans (add_le_add (a f hf hq) (d f hf hq))

private theorem minusPos (E : PrincipalEigenpair S β) {r b : ℝ} {u : SpatialConfig S → ℝ}
    (h : ReadPos E r b u) :
    ReadPos E r b (fun x => -u x) := by
  obtain ⟨U, hu, a⟩ := h
  refine ⟨(-1 : ℝ) • U, fun x => by change -1 * U x = _; rw [hu, neg_one_mul], fun f hf hq => ?_⟩
  rw [show f * ((-1 : ℝ) • U) = (-1 : ℝ) • (f * U) by
    ext x; exact mul_left_comm (f x) (-1) (U x),
    l2Inner_smul_left, neg_one_mul, abs_neg]
  exact a f hf hq

private theorem extendPos (E : PrincipalEigenpair S β) {γ r b : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hγβ : γ ≤ β) (hr : r ∈ Set.Ioc (0 : ℝ) 1)
    {u : SpatialConfig S → ℝ} (h : ReadPos E r b u) (p : S.Edge × Fin 4) :
    ReadPos E (shrinkPos γ r) b (fun x => u x * linkCoordObs S p x) := by
  obtain ⟨U, hu, a⟩ := h
  refine ⟨U * linkCoordObs S p, fun x => congrArg (· * linkCoordObs S p x) (hu x),
    fun f hf hq => ?_⟩
  rw [show f * (U * linkCoordObs S p) = f * linkCoordObs S p * U by
    ext x; exact (mul_assoc (f x) (linkCoordObs S p x) (U x)).trans
      (congrArg (f x * ·) (mul_comm _ _)) |>.symm]
  exact a _ ((dropPos f p).trans hf) (stepPos E hγ0 hγ1 hγβ hr p f hf hq)

private theorem initialPos (E : PrincipalEigenpair S β) (hβ : 0 ≤ β) {s : ℝ} (hs : 0 < s) :
    ReadPos E (s ^ 2) s (fun _ => 1) := by
  refine ⟨1, fun _ => rfl, fun f hf hq => ?_⟩
  rw [show f * (1 : V) = f by ext x; exact mul_one (f x)]
  let a := ip f E.ψ0
  have h := transferOpNorm_inner_nonneg S hβ E (f - a • E.ψ0)
  rw [map_sub, map_smul, transferOpNorm_eigen, l2Inner_sub_left, l2Inner_sub_right,
    l2Inner_smul_right, l2Inner_smul_left, l2Inner_sub_right, l2Inner_smul_right,
    transferOpNorm_selfAdjoint E E.ψ0 f, transferOpNorm_eigen,
    l2Inner_comm _ E.ψ0 f, l2Inner_self_eq_l2NormSq, E.norm_sq_eq_one] at h
  apply le_of_sq_le_sq _ hs.le
  rw [sq_abs]
  unfold a at h
  unfold qPos at hq
  linarith

private def wordPos (E : PrincipalEigenpair S β) (r b : ℝ) (P : SpatialConfig S → SU2Mat) : Prop :=
  ∀ i, ReadPos E r b (fun x => (su2ToS3 (P x)).1 i)

private theorem appendPos (E : PrincipalEigenpair S β) {γ r b : ℝ}
    {P : SpatialConfig S → SU2Mat}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hγβ : γ ≤ β) (hr : r ∈ Set.Ioc (0 : ℝ) 1)
    (hw : wordPos E r b P) (e : S.Edge) (Q : SpatialConfig S → SU2Mat)
    (hQ : Q = (fun x => x e) ∨ Q = (fun x => (x e)⁻¹)) :
    wordPos E (shrinkPos γ r) (4 * b) (fun x => P x * Q x) := by
  have H (i j : Fin 4) : ReadPos E (shrinkPos γ r) b
      (fun x => (su2ToS3 (P x)).1 i * (su2ToS3 (Q x)).1 j) := by
    have h := extendPos E hγ0 hγ1 hγβ hr (hw i) (e, j)
    rcases hQ with rfl | rfl
    · exact h
    have u : (fun x : SpatialConfig S => (su2ToS3 ((x e)⁻¹)).1 j) =
        (fun x => if j = 0 then linkCoordObs S (e, j) x else -linkCoordObs S (e, j) x) := by
      funext x
      obtain ⟨a, c, d, l⟩ := MathIR.YM.SU2WilsonLocalPlaqJumpMoment.su2ToS3_inv_apply (x e)
      fin_cases j <;> simp [a, c, d, l, linkCoordObs] <;> rfl
    simp_rw [congrFun u]
    by_cases z : j = 0
    · simp only [if_pos z]; exact h
    simp only [if_neg z, mul_neg]
    exact minusPos E h
  intro i
  simp_rw [← quaternionCoordMul_su2]
  rw [show 4 * b = b + b + b + b by ring]
  fin_cases i <;>
    simp [quaternionCoordMul, Matrix.mulVec, dotProduct, Fin.sum_univ_four, neg_mul] <;>
    apply plusPos E <;> try apply plusPos E
  all_goals first | exact H _ _ | exact minusPos E (H _ _) | apply plusPos E
  all_goals first | exact H _ _ | exact minusPos E (H _ _)

theorem plaquette_readout_all_beta (E : PrincipalEigenpair S β) (hβ : 0 < β)
    {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1) (f : V) (hf : ip f f ≤ 1)
    (hq : qPos E f ≤ thresholdPos (min β 1) s) (p : S.Plaq) :
    |ip f (mulObs S (bareSpatialPlaquetteObs S p) E.ψ0)| ≤ 64 * s := by
  let γ := min β 1
  have hγ0 : 0 < γ := lt_min hβ zero_lt_one
  have hγ1 : γ ≤ 1 := min_le_right β 1
  have hγβ : γ ≤ β := min_le_left β 1
  have hs' : s ^ 2 ∈ Set.Ioc (0 : ℝ) 1 := ⟨pow_pos hs.1 _, by nlinarith [hs.1, hs.2]⟩
  have a : wordPos E (shrinkPos γ (s ^ 2)) s (fun x => x (S.p0 p)) := by
    intro i
    have h := extendPos E hγ0 hγ1 hγβ hs' (initialPos E hβ.le hs.1) (S.p0 p, i)
    simp only [one_mul] at h
    exact h
  have c := appendPos E hγ0 hγ1 hγβ (shrinkPos_mem_Ioc hγ0 hγ1 hs') a (S.p1 p) _ (Or.inl rfl)
  have d := appendPos E hγ0 hγ1 hγβ
    (shrinkPos_mem_Ioc hγ0 hγ1 (shrinkPos_mem_Ioc hγ0 hγ1 hs')) c (S.p2 p) _ (Or.inr rfl)
  have e := appendPos E hγ0 hγ1 hγβ
    (shrinkPos_mem_Ioc hγ0 hγ1 (shrinkPos_mem_Ioc hγ0 hγ1 (shrinkPos_mem_Ioc hγ0 hγ1 hs')))
    d (S.p3 p) _ (Or.inr rfl)
  obtain ⟨W, hw, hb⟩ := e 0
  have heq : ip f (mulObs S (bareSpatialPlaquetteObs S p) E.ψ0) = ip (f * W) E.ψ0 := by
    refine integral_congr_ae (.of_forall fun x => ?_)
    have hW : W x = bareSpatialPlaquetteObs S p x := by
      rw [hw]
      exact (halfReTr_eq_coord0 (plaqHolonomy S x p)).symm
    change f x * (bareSpatialPlaquetteObs S p x * E.ψ0 x) = (f x * W x) * E.ψ0 x
    rw [hW]; ring
  rw [heq]
  have h64 : 4 * (4 * (4 * s)) = 64 * s := by ring
  rw [← h64]
  exact hb f hf hq

end HeatChannelMathIR

/-- Explicit, volume-uniform lag-1 survival rate in `MathIR` for any `β > 0`, calibrated
directly to Wave 2's `projectedPivotRadius β` variance floor. -/
def mathirPlaqLagRate (β : ℝ) : ℝ :=
  thresholdPos (min β 1) (projectedPivotRadius β / (128 * Real.sqrt 2))

theorem mathirPlaqLagRate_pos {β : ℝ} (hβ : 0 < β) : 0 < mathirPlaqLagRate β := by
  unfold mathirPlaqLagRate
  exact thresholdPos_pos (lt_min hβ zero_lt_one)
    (div_pos (projectedPivotRadius_pos hβ.le) (by positivity))

/-- **Volume-uniform lag-1 survival lower bound in `MathIR` (every `2 ≤ L`, every `β > 0`):**
  `mathirPlaqLagRate β * corr (spatialTorus3D L) E v 0 ≤ corr (spatialTorus3D L) E v 1`. -/
theorem barePlaq_lag1_survival_uniform {L : ℕ} [NeZero L] (hL : 2 ≤ L) {β : ℝ} (hβ : 0 < β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (p : (spatialTorus3D L).Plaq) :
    mathirPlaqLagRate β *
        corr (spatialTorus3D L) E (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 p) 0 ≤
      corr (spatialTorus3D L) E (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 p) 1 := by
  let S := spatialTorus3D L
  let u := smearedSinglePlaqVec S E 0 0 p
  have h0_lb : projectedPivotRadius β ^ 2 / 2 ≤ ‖u‖ ^ 2 :=
    smearedSinglePlaqVec_bare_norm_sq_ge_uniform hL hβ.le E p
  have hr_pos : 0 < projectedPivotRadius β := projectedPivotRadius_pos hβ.le
  have hu_pos : 0 < ‖u‖ := by
    have hsq : 0 < ‖u‖ ^ 2 := lt_of_lt_of_le (div_pos (pow_pos hr_pos 2) (by norm_num)) h0_lb
    by_contra h
    push Not at h
    have hz : ‖u‖ = 0 := le_antisymm h (norm_nonneg u)
    rw [hz] at hsq
    norm_num at hsq
  have hu_ge : projectedPivotRadius β / Real.sqrt 2 ≤ ‖u‖ := by
    have hsq : (projectedPivotRadius β / Real.sqrt 2) ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      exact h0_lb
    exact le_of_sq_le_sq hsq hu_pos.le
  -- Write `u.1 = obsToL2 S g_u` where `g_u = mulObs S (bareSpatialPlaquetteObs S p) E.ψ0 - c • E.ψ0`
  let fObs := smearedSpatialPlaquetteObs S 0 0 p
  let c := ⟪psi0Phys S E, sliceMulPhysOp S fObs
    (smearedSpatialPlaquetteObs_gaugeInvariant S 0 0 p) (psi0Phys S E)⟫
  let g_u : BoundedMeasurableObs (SpatialConfig S) := mulObs S fObs E.ψ0 - c • E.ψ0
  have hu_eq : (u : Lp ℝ 2 (sliceHaar S)) = obsToL2 S g_u := by
    change sliceMulOpL2 S fObs (obsToL2 S E.ψ0) - c • obsToL2 S E.ψ0 = obsToL2 S g_u
    rw [sliceMulOpL2_obsToL2]
    apply Lp.ext
    filter_upwards [obsToL2_coeFn_ae S g_u, obsToL2_coeFn_ae S (mulObs S fObs E.ψ0),
      obsToL2_coeFn_ae S E.ψ0,
      Lp.coeFn_sub (obsToL2 S (mulObs S fObs E.ψ0)) (c • obsToL2 S E.ψ0),
      Lp.coeFn_smul c (obsToL2 S E.ψ0)] with U h1 h2 h3 h4 h5
    rw [h4, Pi.sub_apply, h2, h5, Pi.smul_apply, h3, h1]
    rfl
  let f_unit : BoundedMeasurableObs (SpatialConfig S) := ‖u‖⁻¹ • g_u
  have hunit_ip : l2Inner (sliceHaar S) f_unit f_unit ≤ 1 := by
    have hnorm : l2Inner (sliceHaar S) g_u g_u = ‖u‖ ^ 2 := by
      rw [← obsToL2_inner, ← hu_eq, real_inner_self_eq_norm_sq]
      rfl
    unfold f_unit
    rw [l2Inner_smul_left, l2Inner_smul_right, hnorm]
    have hne : ‖u‖ ≠ 0 := hu_pos.ne'
    have h1 : ‖u‖⁻¹ * (‖u‖⁻¹ * ‖u‖ ^ 2) = 1 := by field_simp [hne]
    rw [h1]
  -- Evaluate `ip f_unit (mulObs S (bareSpatialPlaquetteObs S p) E.ψ0) = ‖u‖`
  have hread_eq : l2Inner (sliceHaar S) f_unit (mulObs S (bareSpatialPlaquetteObs S p) E.ψ0) = ‖u‖ := by
    have hbare : mulObs S (bareSpatialPlaquetteObs S p) E.ψ0 = mulObs S fObs E.ψ0 := by
      ext U; rfl
    rw [hbare]
    have horth : l2Inner (sliceHaar S) g_u E.ψ0 = 0 := by
      rw [← obsToL2_inner, ← hu_eq, real_inner_comm]
      exact smearedSinglePlaqVec_orth S E 0 0 p
    have hgu_self : l2Inner (sliceHaar S) g_u (mulObs S fObs E.ψ0) = ‖u‖ ^ 2 := by
      have hsub : mulObs S fObs E.ψ0 = g_u + c • E.ψ0 := by
        ext U; change fObs U * E.ψ0 U = (fObs U * E.ψ0 U - c * E.ψ0 U) + c * E.ψ0 U; ring
      rw [hsub, l2Inner_add_right, l2Inner_smul_right, horth, mul_zero, add_zero,
        ← obsToL2_inner, ← hu_eq, real_inner_self_eq_norm_sq]
      rfl
    unfold f_unit
    rw [l2Inner_smul_left, hgu_self]
    field_simp [hu_pos.ne']
  -- Evaluate `qPos E f_unit = corr S E u 1 / ‖u‖ ^ 2`
  have hq_eq : qPos E f_unit = corr S E u 1 / ‖u‖ ^ 2 := by
    unfold qPos f_unit
    rw [map_smul, l2Inner_smul_left, l2Inner_smul_right]
    have hT : l2Inner (sliceHaar S) g_u (transferOpNorm E g_u) = corr S E u 1 := by
      unfold corr
      rw [pow_one, pow_one, Submodule.coe_inner]
      change l2Inner (sliceHaar S) g_u (E.r0⁻¹ • transferOp S β g_u) =
        E.r0⁻¹ * ⟪(u : Lp ℝ 2 (sliceHaar S)), transferOpL2 S β (u : Lp ℝ 2 (sliceHaar S))⟫
      rw [l2Inner_smul_right, hu_eq, transferOpL2_obsToL2, obsToL2_inner]
    rw [hT]
    field_simp [hu_pos.ne']
  -- By contradiction: if `corr 1 < mathirPlaqLagRate β * corr 0`, then `qPos E f_unit ≤ thresholdPos`,
  -- so `‖u‖ ≤ 64 * (projectedPivotRadius β / (128 * √2)) = (projectedPivotRadius β / √2) / 2 < ‖u‖`!
  rw [corr_zero]
  by_contra hlt
  push Not at hlt
  have hq_le : qPos E f_unit ≤ mathirPlaqLagRate β := by
    rw [hq_eq, div_le_iff₀ (pow_pos hu_pos 2)]
    exact hlt.le
  let s := projectedPivotRadius β / (128 * Real.sqrt 2)
  have hs_pos : 0 < s := div_pos hr_pos (by positivity)
  have hs_le_one : s ≤ 1 := by
    have hr_le : projectedPivotRadius β ≤ 1 := by
      unfold projectedPivotRadius projectedStapleConstant
      have hexp : (1 : ℝ) ≤ Real.exp 3 := by
        have := Real.add_one_le_exp (3 : ℝ); linarith
      have hpi : (1 : ℝ) ≤ Real.sqrt Real.pi := by
        rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]
        linarith [Real.pi_gt_three]
      have hprod : (1 : ℝ) ≤ Real.exp 3 * Real.sqrt Real.pi :=
        one_le_mul_of_one_le_of_one_le hexp hpi
      have hden : (1 : ℝ) ≤ 4 * (2 * Real.exp 3 * Real.sqrt Real.pi) * (1 + 6 * β) := by
        nlinarith [hβ, hprod]
      exact inv_le_one_of_one_le₀ hden
    have hden : (1 : ℝ) ≤ 128 * Real.sqrt 2 := by
      have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      linarith
    exact (div_le_one (by positivity)).mpr (hr_le.trans hden)
  have hbd := plaquette_readout_all_beta E hβ ⟨hs_pos, hs_le_one⟩ f_unit hunit_ip hq_le p
  rw [hread_eq, abs_of_pos hu_pos] at hbd
  have h64 : 64 * s = (projectedPivotRadius β / Real.sqrt 2) / 2 := by
    dsimp only [s]; ring
  rw [h64] at hbd
  have hpos_half : 0 < projectedPivotRadius β / Real.sqrt 2 := div_pos hr_pos (by positivity)
  linarith

/-- **Volume-uniform all-lag positive survival in `MathIR` (every `2 ≤ L`, every `β > 0`, every `n : ℕ`):**
  `mathirPlaqLagRate β ^ n * (projectedPivotRadius β ^ 2 / 2) ≤ corr (spatialTorus3D L) E v n`. -/
theorem barePlaq_allLag_survival_uniform {L : ℕ} [NeZero L] (hL : 2 ≤ L) {β : ℝ} (hβ : 0 < β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (p : (spatialTorus3D L).Plaq) (n : ℕ) :
    mathirPlaqLagRate β ^ n * (projectedPivotRadius β ^ 2 / 2) ≤
      corr (spatialTorus3D L) E (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 p) n := by
  let S := spatialTorus3D L
  let u := smearedSinglePlaqVec S E 0 0 p
  have h0 : projectedPivotRadius β ^ 2 / 2 ≤ corr S E u 0 := by
    rw [corr_zero]
    exact smearedSinglePlaqVec_bare_norm_sq_ge_uniform hL hβ.le E p
  cases n with
  | zero =>
    simpa only [pow_zero, one_mul] using h0
  | succ m =>
    have hlag1 := barePlaq_lag1_survival_uniform hL hβ E p
    have hpow := corr_pow_lower_of_first_ratio (S := S) (hβ := hβ.le) (E := E) (v := u)
      (smearedSinglePlaqVec_orth S E 0 0 p) m (mathirPlaqLagRate_pos hβ) hlag1
    exact (mul_le_mul_of_nonneg_left h0 (pow_nonneg (mathirPlaqLagRate_pos hβ).le (m + 1))).trans hpow

/-! ## 2. Complete monotonicity of centered transfer correlators and their limits -/

private theorem cmDiff_geom (r : ℝ) (k n : ℕ) :
    cmDiff k (fun m => r ^ m) n = r ^ n * (1 - r) ^ k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [cmDiff_succ, ih n, ih (n + 1), pow_succ, pow_succ]
    ring

private theorem cmDiff_const_one (k n : ℕ) :
    cmDiff k (fun _ => (1 : ℝ)) n = if k = 0 then 1 else 0 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [cmDiff_succ, ih n, ih (n + 1)]
    cases k <;> simp

private theorem cmDiff_add (a b : ℕ → ℝ) (k n : ℕ) :
    cmDiff k (fun m => a m + b m) n = cmDiff k a n + cmDiff k b n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [cmDiff_succ, cmDiff_succ, cmDiff_succ, ih n, ih (n + 1)]
    ring

private theorem cmDiff_tendsto {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ}
    (hlim : ∀ n : ℕ, Tendsto (fun j => a j n) atTop (𝓝 (b n))) (k n : ℕ) :
    Tendsto (fun j => cmDiff k (a j) n) atTop (𝓝 (cmDiff k b n)) := by
  induction k generalizing n with
  | zero => exact hlim n
  | succ k ih =>
    simp only [cmDiff_succ]
    exact (ih n).sub (ih (n + 1))

theorem isCompletelyMonotone_of_tendsto {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ}
    (hcm : ∀ j, IsCompletelyMonotone (a j))
    (hlim : ∀ n : ℕ, Tendsto (fun j => a j n) atTop (𝓝 (b n))) :
    IsCompletelyMonotone b := fun k n =>
  ge_of_tendsto' (cmDiff_tendsto hlim k n) (fun j => hcm j k n)

theorem isCompletelyMonotone_one_add {a : ℕ → ℝ} (hcm : IsCompletelyMonotone a) :
    IsCompletelyMonotone (fun n => 1 + a n) := by
  intro k n
  rw [cmDiff_add, cmDiff_const_one]
  split_ifs
  · linarith [hcm k n]
  · linarith [hcm k n]

/-- **Every centered transfer-matrix correlator `corr S E v` (`0 ≤ β`, `v ⊥ ψ₀`) is completely
monotone (`IsCompletelyMonotone (corr S E v)`).** -/
theorem isCompletelyMonotone_corr (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (v : physSubspace S)
    (hv : ⟪psi0Phys S E, v⟫ = 0) :
    IsCompletelyMonotone (corr S E v) := by
  -- Helper: `cmDiff k (corr S E v) (n + 1) = ∑' j, weight j * rate j ^ (n + 1) * (1 - rate j) ^ k`
  have hrate : ∀ j : physPosIdx S hβ, 0 ≤ rate S hβ E j ∧ rate S hβ E j ≤ 1 := by
    intro j
    unfold rate
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · refine ⟨div_nonneg ((physTransferOpL2_spectral S hβ).1 j.val) E.r0_pos.le, ?_⟩
      exact (div_le_one E.r0_pos).mpr (by
        have h1 := (physTransferOpL2_spectral S hβ).2.2.1 (Nat.zero_le j.val)
        rw [(physEigenval_zero_eq_r0 S hβ E).1] at h1
        exact h1)
  have hon : Orthonormal ℝ (fun j : physPosIdx S hβ => physEigenvec S hβ j.val) :=
    (physTransferOpL2_spectral S hβ).2.2.2.2.1
  have hsum_w : Summable (fun j : physPosIdx S hβ => weight S hβ v j) :=
    summable_of_sum_le (fun j => sq_nonneg _) (fun s => by
      have hle := hon.sum_inner_products_le (s := s) v
      simpa only [weight, Real.norm_eq_abs, sq_abs] using hle)
  have hbessel' : ∑' j : physPosIdx S hβ, weight S hβ v j ≤ corr S E v 0 := by
    rw [corr_zero]
    exact hsum_w.tsum_le_of_sum_le fun s => by
      simpa only [weight, Real.norm_eq_abs, sq_abs] using hon.sum_inner_products_le (s := s) v
  have hsum_term : ∀ (k m : ℕ), Summable (fun j : physPosIdx S hβ =>
      weight S hβ v j * rate S hβ E j ^ m * (1 - rate S hβ E j) ^ k) := fun k m =>
    Summable.of_nonneg_of_le
      (fun j => mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (hrate j).1 m))
        (pow_nonneg (sub_nonneg.mpr (hrate j).2) k))
      (fun j => by
        have h1 : rate S hβ E j ^ m ≤ 1 := pow_le_one₀ (hrate j).1 (hrate j).2
        have h2 : (1 - rate S hβ E j) ^ k ≤ 1 :=
          pow_le_one₀ (sub_nonneg.mpr (hrate j).2) (by linarith [(hrate j).1])
        calc weight S hβ v j * rate S hβ E j ^ m * (1 - rate S hβ E j) ^ k
            ≤ weight S hβ v j * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) h2
                (pow_nonneg (sub_nonneg.mpr (hrate j).2) k) (mul_nonneg (sq_nonneg _) zero_le_one)
          _ = weight S hβ v j := by ring)
      hsum_w
  have hsum_succ : ∀ (k n : ℕ),
      cmDiff k (corr S E v) (n + 1) =
        ∑' j : physPosIdx S hβ,
          weight S hβ v j * rate S hβ E j ^ (n + 1) * (1 - rate S hβ E j) ^ k := by
    intro k
    induction k with
    | zero =>
      intro n
      rw [cmDiff_zero, corr_succ_eq_spectral S hβ E v hv n]
      congr 1; funext j; rw [pow_zero, mul_one, mul_comm]
    | succ k ih =>
      intro n
      rw [cmDiff_succ, ih n, ih (n + 1), ← (hsum_term k (n + 1)).tsum_sub (hsum_term k (n + 2))]
      congr 1; funext j
      rw [pow_succ (rate S hβ E j) (n + 1), pow_succ (1 - rate S hβ E j) k]
      ring
  have hcm_succ : ∀ k n : ℕ, 0 ≤ cmDiff k (corr S E v) (n + 1) := by
    intro k n
    rw [hsum_succ k n]
    refine tsum_nonneg fun j => ?_
    have hr := hrate j
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hr.1 _))
      (pow_nonneg (sub_nonneg.mpr hr.2) _)
  have hsum_k : ∀ k : ℕ, Summable (fun j : physPosIdx S hβ =>
      weight S hβ v j * (1 - rate S hβ E j) ^ k) := fun k => by
    simpa only [pow_zero, mul_one] using hsum_term k 0
  have h0_ge : ∀ k : ℕ,
      (∑' j : physPosIdx S hβ, weight S hβ v j * (1 - rate S hβ E j) ^ k) ≤
        cmDiff k (corr S E v) 0 := by
    intro k
    induction k with
    | zero =>
      simpa only [cmDiff_zero, pow_zero, mul_one] using hbessel'
    | succ k ih =>
      rw [cmDiff_succ, hsum_succ k 0]
      have hdiff : (∑' j : physPosIdx S hβ, weight S hβ v j * (1 - rate S hβ E j) ^ (k + 1)) =
          (∑' j : physPosIdx S hβ, weight S hβ v j * (1 - rate S hβ E j) ^ k) -
          (∑' j : physPosIdx S hβ, weight S hβ v j * rate S hβ E j ^ 1 * (1 - rate S hβ E j) ^ k) := by
        rw [← (hsum_k k).tsum_sub (hsum_term k 1)]
        congr 1; funext j; rw [pow_one, pow_succ]; ring
      rw [hdiff]
      linarith
  intro k n
  cases n with
  | zero =>
    refine le_trans ?_ (h0_ge k)
    refine tsum_nonneg fun j =>
      mul_nonneg (sq_nonneg _) (pow_nonneg (sub_nonneg.mpr (hrate j).2) k)
  | succ m => exact hcm_succ k m

/-! ## 3. Unified 100% zero-hypothesis strong-coupling OS package on `0 < β < 1 / 7` -/

/-- **100% Zero-Hypothesis Unified Strong-Coupling OS Package on `0 < β < 1 / 7`:**
combines:
- `SU2ContinuumCrosswordBridge.strongCoupling_unconditional_spectral_measure_hamiltonian_gap`,
- `barePlaq_allLag_survival_uniform` (all-lag positive survival, ruling out `T|_{Ω⊥} = 0`),
- `isCompletelyMonotone_corr` + `ContinuumBernsteinWidderSpectralBridge.continuum_cm_bernstein_and_mass_gap_bridge`
  (complete monotonicity, Bernstein–Widder moment convergence, spectral-measure uniqueness,
  spectral gap, strictly positive excited spectral weight `0 < ν (Ici M_lat)`, continuous-time
  OS semigroup contraction, and Hamiltonian form mass gap).

ZERO external hypotheses — holds for every `0 < β < 1 / 7`! -/
theorem strongCoupling_full_os_package
    {β : ℝ} (hβ : 0 < β) (h7 : 7 * β < 1) :
    let L : ℕ → ℕ := fun k => k + 3
    let S_sl : ℕ → SpatialSlice := fun k => spatialTorus3D (L k)
    let E : ∀ k, PrincipalEigenpair (S_sl k) β := fun k => canonicalPrincipalEigenpair (S_sl k) β
    let p0 : ∀ k, (S_sl k).Plaq := fun _ => ((0, 0, 0), 0)
    let v : ∀ k, physSubspace (S_sl k) := fun k => smearedSinglePlaqVec (S_sl k) (E k) 0 0 (p0 k)
    let S_full : ℕ → ℕ → ℝ := fun k t => 1 + corr (S_sl k) (E k) (v k) t
    let M_lat : ℝ := -Real.log (7 * β)
    0 < M_lat ∧
    ∃ (φ : ℕ → ℕ) (S_full_cont : ℕ → ℝ),
      StrictMono φ ∧
      (∀ t : ℕ, Tendsto (fun j => S_full (φ j) t) atTop (𝓝 (S_full_cont t))) ∧
      (∀ t : ℕ, |S_full_cont t - 1| ≤ Real.exp (-M_lat * (t : ℝ))) ∧
      (∀ t : ℕ,
        0 < mathirPlaqLagRate β ^ t * (projectedPivotRadius β ^ 2 / 2) ∧
        mathirPlaqLagRate β ^ t * (projectedPivotRadius β ^ 2 / 2) ≤ S_full_cont t - 1) ∧
      IsCompletelyMonotone S_full_cont ∧
      (∀ m : ℕ, Tendsto (fun N : ℕ => ∫ x, x ^ m ∂(bernsteinMeasure S_full_cont N))
        atTop (𝓝 (S_full_cont m))) ∧
      (∀ (ν₁ ν₂ : Measure ℝ) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂],
        ν₁ (Set.Iio 0) = 0 → ν₂ (Set.Iio 0) = 0 →
        (∀ n : ℕ, S_full_cont n = laplaceCorr ν₁ (n : ℝ)) →
        (∀ n : ℕ, S_full_cont n = laplaceCorr ν₂ (n : ℝ)) →
        ∀ t : ℝ, 0 ≤ t → laplaceCorr ν₁ t = laplaceCorr ν₂ t) ∧
      (∀ (ν : Measure ℝ) [IsFiniteMeasure ν] (hsupp : ν (Set.Iio 0) = 0),
        (∀ n : ℕ, S_full_cont n = laplaceCorr ν (n : ℝ)) →
        vacMass ν = 1 →
        ν (Set.Ioo 0 M_lat) = 0 ∧
        0 < ν (Set.Ici M_lat) ∧
        (∀ (f : Lp ℝ 2 ν), ⟪f, osVacuum ν⟫ = 0 → ∀ (t : ℝ) (ht : 0 ≤ t),
          ‖osSemigroup ν hsupp t ht f‖ ≤ Real.exp (-M_lat * t) * ‖f‖) ∧
        (∀ (f : Lp ℝ 2 ν), ⟪f, osVacuum ν⟫ = 0 → osHamiltonianFormDomain ν f →
          M_lat * ‖f‖ ^ 2 ≤ osHamiltonianForm ν f)) := by
  let L : ℕ → ℕ := fun k => k + 3
  let S_sl : ℕ → SpatialSlice := fun k => spatialTorus3D (L k)
  let E : ∀ k, PrincipalEigenpair (S_sl k) β := fun k => canonicalPrincipalEigenpair (S_sl k) β
  let p0 : ∀ k, (S_sl k).Plaq := fun _ => ((0, 0, 0), 0)
  let v : ∀ k, physSubspace (S_sl k) := fun k => smearedSinglePlaqVec (S_sl k) (E k) 0 0 (p0 k)
  let S_corr : ℕ → ℕ → ℝ := fun k t => corr (S_sl k) (E k) (v k) t
  let S_full : ℕ → ℕ → ℝ := fun k t => 1 + S_corr k t
  let M_lat : ℝ := -Real.log (7 * β)
  obtain ⟨hM_pos, φ, S_cont, hφ_mono, hS_lim, _hSpec0⟩ :=
    strongCoupling_unconditional_spectral_measure_hamiltonian_gap hβ h7
  let S_full_cont : ℕ → ℝ := fun t => 1 + S_cont t
  have hS_full_lim : ∀ t : ℕ, Tendsto (fun j => S_full (φ j) t) atTop (𝓝 (S_full_cont t)) :=
    fun t => tendsto_const_nhds.add (hS_lim t)
  -- Complete monotonicity of `S_cont` and `S_full_cont`
  have hcm_corr : ∀ k, IsCompletelyMonotone (S_corr k) := fun k =>
    isCompletelyMonotone_corr (S_sl k) hβ.le (E k) (v k)
      (smearedSinglePlaqVec_orth (S_sl k) (E k) 0 0 (p0 k))
  have hcm_cont : IsCompletelyMonotone S_cont :=
    isCompletelyMonotone_of_tendsto (fun j => hcm_corr (φ j)) hS_lim
  have hcm_full : IsCompletelyMonotone S_full_cont :=
    isCompletelyMonotone_one_add hcm_cont
  -- Strict all-lag positive survival from `barePlaq_allLag_survival_uniform`
  have hSurv : ∀ t : ℕ,
      0 < mathirPlaqLagRate β ^ t * (projectedPivotRadius β ^ 2 / 2) ∧
      mathirPlaqLagRate β ^ t * (projectedPivotRadius β ^ 2 / 2) ≤ S_full_cont t - 1 := by
    intro t
    have hpos : 0 < mathirPlaqLagRate β ^ t * (projectedPivotRadius β ^ 2 / 2) :=
      mul_pos (pow_pos (mathirPlaqLagRate_pos hβ) t)
        (div_pos (pow_pos (projectedPivotRadius_pos hβ.le) 2) (by norm_num))
    have hle : mathirPlaqLagRate β ^ t * (projectedPivotRadius β ^ 2 / 2) ≤ S_cont t :=
      ge_of_tendsto' (hS_lim t) fun j =>
        barePlaq_allLag_survival_uniform (by dsimp [L]; omega : 2 ≤ L (φ j)) hβ (E (φ j)) (p0 (φ j)) t
    exact ⟨hpos, by dsimp [S_full_cont]; linarith⟩
  -- Exponential decay `|S_full_cont t - 1| ≤ exp (-M_lat * t)` from `ir_transferGap`
  have hDecay : ∀ t : ℕ, |S_full_cont t - 1| ≤ Real.exp (-M_lat * (t : ℝ)) := by
    intro t
    have hnn : 0 ≤ S_cont t := le_trans (hSurv t).1.le (by
      have := (hSurv t).2; dsimp [S_full_cont] at this; linarith)
    have hle_j : ∀ j : ℕ, S_corr (φ j) t ≤ Real.exp (-M_lat * (t : ℝ)) := by
      intro j
      have hGap := ir_transferGap hβ h7 (L (φ j)) (by dsimp [L]; omega : 3 ≤ L (φ j))
      -- Reuse `v (φ j) ∈ denseGaugeInvOrthSet` and `‖v (φ j)‖² ≤ 1`
      let k := φ j
      let f := smearedSpatialPlaquetteObs (S_sl k) 0 0 (p0 k)
      let c := l2Inner (sliceHaar (S_sl k)) (mulObs (S_sl k) f (E k).ψ0) (E k).ψ0
      let φ_obs : BoundedMeasurableObs (SpatialConfig (S_sl k)) :=
        mulObs (S_sl k) f (E k).ψ0 - c • (E k).ψ0
      have hv_mem : v k ∈ denseGaugeInvOrthSet (L k) β := by
        refine ⟨φ_obs, ?_, ?_, ?_⟩
        · intro g U
          change f (gaugeAct _ g U) * (E k).ψ0 (gaugeAct _ g U) - c * (E k).ψ0 (gaugeAct _ g U) =
            f U * (E k).ψ0 U - c * (E k).ψ0 U
          rw [smearedSpatialPlaquetteObs_gaugeInvariant (S_sl k) 0 0 (p0 k) g U,
            canonicalPrincipalEigenpair_gaugeInvariant (S_sl k) β g U]
        · unfold φ_obs
          rw [l2Inner_sub_left, l2Inner_smul_left]
          have hnorm : l2Inner (sliceHaar (S_sl k)) (E k).ψ0 (E k).ψ0 = 1 := by
            have h := (E k).norm_sq_eq_one
            unfold l2NormSq at h
            simpa only [l2Inner, sq] using h
          rw [hnorm, mul_one, sub_self]
        · have hvc : ⟪psi0Phys (S_sl k) (E k),
              sliceMulPhysOp (S_sl k) f (smearedSpatialPlaquetteObs_gaugeInvariant (S_sl k) 0 0 (p0 k))
                (psi0Phys (S_sl k) (E k))⟫ = c := by
            change ⟪obsToL2 (S_sl k) (E k).ψ0,
              sliceMulOpL2 (S_sl k) f (obsToL2 (S_sl k) (E k).ψ0)⟫ = c
            rw [sliceMulOpL2_obsToL2, obsToL2_inner, l2Inner_comm]
          change sliceMulOpL2 (S_sl k) f (obsToL2 (S_sl k) (E k).ψ0) -
              ⟪psi0Phys (S_sl k) (E k), sliceMulPhysOp (S_sl k) f
                (smearedSpatialPlaquetteObs_gaugeInvariant (S_sl k) 0 0 (p0 k))
                (psi0Phys (S_sl k) (E k))⟫ • obsToL2 (S_sl k) (E k).ψ0 = obsToL2 (S_sl k) φ_obs
          rw [hvc, sliceMulOpL2_obsToL2]
          apply Lp.ext
          filter_upwards [obsToL2_coeFn_ae (S_sl k) φ_obs,
            obsToL2_coeFn_ae (S_sl k) (mulObs (S_sl k) f (E k).ψ0),
            obsToL2_coeFn_ae (S_sl k) (E k).ψ0,
            Lp.coeFn_sub (obsToL2 (S_sl k) (mulObs (S_sl k) f (E k).ψ0)) (c • obsToL2 (S_sl k) (E k).ψ0),
            Lp.coeFn_smul c (obsToL2 (S_sl k) (E k).ψ0)] with U h1 h2 h3 h4 h5
          rw [h4, Pi.sub_apply, h2, h5, Pi.smul_apply, h3, h1]
          rfl
      have hv_le1 : ‖v k‖ ^ 2 ≤ 1 := by
        change ‖smearedSinglePlaqVec (S_sl k) (E k) 0 0 (p0 k)‖ ^ 2 ≤ 1
        unfold smearedSinglePlaqVec
        rw [centeredMark_norm_sq_eq_groundState_variance]
        refine (ProbabilityTheory.variance_le_expectation_sq f.measurable'.aestronglyMeasurable).trans ?_
        calc ∫ U, (f U) ^ 2 ∂(groundStateMeasure (E k))
            ≤ ∫ _U, (1 : ℝ) ∂(groundStateMeasure (E k)) := by
              refine integral_mono ?_ (integrable_const 1) fun U => ?_
              · refine Integrable.of_bound (f.measurable'.pow_const 2).aestronglyMeasurable 1
                  (Eventually.of_forall fun U' => ?_)
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
                have h1 : |f U'| ≤ 1 := abs_le.mpr (halfReTr_mem_Icc _)
                nlinarith [abs_nonneg (f U')]
              · rw [← sq_abs]
                have h1 : |f U| ≤ 1 := abs_le.mpr (halfReTr_mem_Icc _)
                nlinarith [abs_nonneg (f U)]
          _ = 1 := by rw [integral_const, probReal_univ, one_smul]
      have hle := hasTransferGap_corr_le hGap hv_mem t
      have hexp_eq : Real.exp (-M_lat) ^ t = Real.exp (-M_lat * (t : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      calc S_corr k t ≤ ‖v k‖ ^ 2 * Real.exp (-M_lat) ^ t := hle
        _ ≤ 1 * Real.exp (-M_lat) ^ t :=
            mul_le_mul_of_nonneg_right hv_le1 (pow_nonneg (Real.exp_pos _).le t)
        _ = Real.exp (-M_lat * (t : ℝ)) := by rw [one_mul, hexp_eq]
    have hlim_le : S_cont t ≤ Real.exp (-M_lat * (t : ℝ)) :=
      le_of_tendsto' (hS_lim t) hle_j
    have hsub : S_full_cont t - 1 = S_cont t := by dsimp [S_full_cont]; ring
    rw [hsub, abs_of_nonneg hnn]
    exact hlim_le
  -- Snap into `continuum_cm_bernstein_and_mass_gap_bridge`
  have hDec_sub : ∀ n : ℕ, S_full_cont n - (1 : ℝ) ^ 2 ≤ 1 * Real.exp (-M_lat * (n : ℝ)) := fun n => by
    rw [one_pow, one_mul]
    exact (le_abs_self _).trans (hDecay n)
  obtain ⟨hBern, hUniq, hGapBridge⟩ :=
    continuum_cm_bernstein_and_mass_gap_bridge S_full_cont 1 1 M_lat hcm_full hM_pos hDec_sub
  refine ⟨hM_pos, φ, S_full_cont, hφ_mono, hS_full_lim, hDecay, hSurv, hcm_full, hBern,
    fun ν₁ ν₂ _ _ h1 h2 hR1 hR2 => (hUniq ν₁ ν₂ h1 h2 hR1 hR2).2, ?_⟩
  intro ν _ hsupp hRep hVac
  obtain ⟨hgap, hsemi, hham⟩ := hGapBridge ν hsupp hRep (by rw [one_pow, hVac])
  -- Strictly positive excited spectral weight `0 < ν (Set.Ici M_lat)` from `0 < S_full_cont 0 - 1`
  have hpos_exc : 0 < ν (Set.Ici M_lat) := by
    by_contra hnot
    have hIci0 : ν (Set.Ici M_lat) = 0 := le_antisymm (not_lt.mp hnot) bot_le
    have hIoi0 : ν (Set.Ioi (0 : ℝ)) = 0 := by
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) M_lat ∪ Set.Ici M_lat := by
        ext E
        simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
        constructor
        · intro hE
          rcases lt_or_ge E M_lat with hlt | hge
          · exact Or.inl ⟨hE, hlt⟩
          · exact Or.inr hge
        · rintro (⟨hE, _⟩ | hge)
          · exact hE
          · exact lt_of_lt_of_le hM_pos hge
      rw [hunion]
      exact le_antisymm ((measure_union_le _ _).trans (by rw [hgap, hIci0, add_zero])) bot_le
    have h0_eq : S_full_cont 0 - 1 = 0 := by
      rw [hRep 0, ← hVac, laplaceCorr_sub_vacMass_eq_setIntegral_Ioi hsupp (by norm_num : (0 : ℝ) ≤ (0 : ℕ))]
      simp [Measure.restrict_eq_zero.mpr hIoi0]
    linarith [(hSurv 0).1, (hSurv 0).2]
  exact ⟨hgap, hpos_exc, hsemi, hham⟩

#print axioms mathirPlaqLagRate_pos
#print axioms barePlaq_lag1_survival_uniform
#print axioms barePlaq_allLag_survival_uniform
#print axioms isCompletelyMonotone_corr
#print axioms strongCoupling_full_os_package

end MathIR.YM.SU2StrongCouplingFullOSPackage
