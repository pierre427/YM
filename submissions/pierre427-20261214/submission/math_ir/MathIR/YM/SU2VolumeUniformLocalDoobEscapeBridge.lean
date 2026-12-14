/-
  MathIR/YM/SU2VolumeUniformLocalDoobEscapeBridge.lean

  Volume-Uniform 1-Slice Doob Escape Bound for Any Finite Link-Supported Local Collar
  (`∀ U, exp(-12 |β| |A|) * μ_Haar(G) ≤ P(1_G)(U)`) & Exact Asymptotically Free
  Trajectory Exponent Audit

  Status: kernel-checked exploratory_research module
  (`2026-12-02`; `leanprover/lean4:v4.32.0`, targeted Mathlib imports only, zero `sorry`, zero
  `admit`, zero `axiom`, zero `native_decide`, zero warnings, standard axioms
  `[propext, Classical.choice, Quot.sound]`).

  Mathematical content (dispatch item `seq 3885`, separate from pinned central-slice HGR
  and IMS cutoff):
  1. **Link support & exact 4-plaquette incidence (`incidentPlaqs`, `affectedPlaqs`):**
     For any finite edge set `A : Finset (spatialTorus3D L).Edge`, every edge belongs to at most
     `4` spatial plaquettes on the 3D torus, so `|(affectedPlaqs A)| ≤ 4 * |A|`.
  2. **Volume-uniform Wilson transfer-kernel & principal-eigenfunction fiber oscillation:**
     For any configurations `V, V'` agreeing everywhere outside `A`,
       `exp(-6 * |β| * |A|) * K_β(U, V) ≤ K_β(U, V')`,
     and from the principal eigenfunction integral equation `E.eigen` (`E.r0 * E.ψ0 V = ∫ K_β(V, W) E.ψ0 W`),
       `exp(-6 * |β| * |A|) * E.ψ0 V ≤ E.ψ0 V'` —
     strictly independent of the global torus side `L` and number of blocks `m`.
  3. **Exterior-conditioned volume-uniform 1-step Doob escape (`doobMarkovOp_indObs_ge_volumeUniform`):**
     Via `sliceHaar`-preserving fiber resampling `mergeOn S A V V'`, for ANY measurable event `G`
     depending only on links in `A` (including `wilsonPlaqSetGoodSlice L Q ε` for the centered
     collar `centeredCollarExteriorPlaqs L B_blk m s j r` AND any buffered support `Q_buf` with
     link support `A = plaqSetEdges Q`):
       `∀ U, Real.exp (-12 * |β| * (A.card : ℝ)) * (sliceHaar (spatialTorus3D L) G).toReal`
         `≤ doobMarkovOp E (indObs G hG) U`,
     and plugging into `killedLambdaK_ge_of_oneStep_doob_escape`:
       `(1 / 4) * Real.exp (-12 * |β| * (A.card : ℝ)) * (sliceHaar (spatialTorus3D L) G).toReal`
         `≤ killedLambdaK E (Y0 ⁻¹' Gᶜ)`.
  4. **Exact asymptotically free trajectory exponent audit (`afSpacing Λ β`):**
     For a fixed support size `|A| ≥ 4`, `12 * |A| ≥ 48 > afExponent = 3 * π² / 11`,
     so `exp(-12 * β * |A|) * c_Haar / afSpacing Λ β → 0` as `β → +∞`.
     The displayed lower bound loses its physical-scale strength even after removing the global
     volume factor. A uniform constant chance of escape in `O(1/a)` Doob steps would suffice
     by the multistep variational comparison.
-/

import MathIR.YM.SU2DoobMultiStepLyapunovKilledBridge
import MathIR.YM.R2ZeroModeH2RawKineticDefectLBBridge

open scoped BigOperators NNReal ENNReal
open MeasureTheory Filter Topology
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.BridgeOneColorFactorization
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2VacuumOverlappingBlockComparison
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.SU2ThreeSliceBadExteriorVariance
open MathIR.YM.SU2WilsonBadExteriorEscape
open MathIR.YM.SU2FixedPhysicalBadBlockBudget
open MathIR.YM.SU2GlobalGoodSuperpolyKilledObstruction
open MathIR.YM.SU2ThreeSlicePathShiftKilledBridge
open MathIR.YM.SU2ActualKilledLambdaAndCenteredCollar
open MathIR.YM.SU2KilledSurvivalToVariational

namespace MathIR.YM.SU2VolumeUniformLocalDoobEscape

noncomputable section

-- ============================================================================
-- Section 1: Link Support & Exact 4-Plaquette Incidence on `spatialTorus3D L`
-- ============================================================================

section PlaquetteIncidence

/-- Union of the 4 edges of every plaquette in a finite plaquette set `Q`. -/
def plaqSetEdges {L : ℕ} [NeZero L] (Q : Finset (spatialTorus3D L).Plaq) :
    Finset (spatialTorus3D L).Edge :=
  Q.biUnion fun q => Finset.univ.image (plaqEdge (spatialTorus3D L) q)

lemma plaqSetEdges_card_le {L : ℕ} [NeZero L] (Q : Finset (spatialTorus3D L).Plaq) :
    (plaqSetEdges Q).card ≤ 4 * Q.card := by
  unfold plaqSetEdges
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ q ∈ Q, (Finset.univ.image (plaqEdge (spatialTorus3D L) q)).card
      ≤ ∑ _q ∈ Q, 4 := Finset.sum_le_sum fun q _ =>
          Finset.card_image_le.trans (by simp)
    _ = Q.card * 4 := by simp
    _ = 4 * Q.card := Nat.mul_comm _ _

lemma plaqEdge_mem_plaqSetEdges {L : ℕ} [NeZero L] {Q : Finset (spatialTorus3D L).Plaq}
    {q : (spatialTorus3D L).Plaq} (hq : q ∈ Q) (k : Fin 4) :
    plaqEdge (spatialTorus3D L) q k ∈ plaqSetEdges Q := by
  unfold plaqSetEdges
  rw [Finset.mem_biUnion]
  exact ⟨q, hq, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩

/-- Explicit 4-element list of spatial plaquettes incident to an edge `e` on `spatialTorus3D L`. -/
def incidentPlaqsList {L : ℕ} [NeZero L] (e : (spatialTorus3D L).Edge) :
    List (spatialTorus3D L).Plaq :=
  let x := e.1.1
  let y := e.1.2.1
  let z := e.1.2.2
  match e.2 with
  | ⟨0, _⟩ => [((x, y, z), ⟨0, by omega⟩), ((x, y - 1, z), ⟨0, by omega⟩),
               ((x, y, z), ⟨2, by omega⟩), ((x, y, z - 1), ⟨2, by omega⟩)]
  | ⟨1, _⟩ => [((x, y, z), ⟨0, by omega⟩), ((x - 1, y, z), ⟨0, by omega⟩),
               ((x, y, z), ⟨1, by omega⟩), ((x, y, z - 1), ⟨1, by omega⟩)]
  | ⟨2, _⟩ => [((x, y, z), ⟨1, by omega⟩), ((x, y - 1, z), ⟨1, by omega⟩),
               ((x, y, z), ⟨2, by omega⟩), ((x - 1, y, z), ⟨2, by omega⟩)]

/-- Explicit 4-element Finset of spatial plaquettes incident to an edge `e` on `spatialTorus3D L`. -/
def incidentPlaqs {L : ℕ} [NeZero L] (e : (spatialTorus3D L).Edge) :
    Finset (spatialTorus3D L).Plaq :=
  (incidentPlaqsList e).toFinset

lemma incidentPlaqs_card_le {L : ℕ} [NeZero L] (e : (spatialTorus3D L).Edge) :
    (incidentPlaqs e).card ≤ 4 := by
  rcases e with ⟨⟨x, y, z⟩, d⟩
  fin_cases d <;> exact List.toFinset_card_le _

/-- Every plaquette `p` containing edge `e` belongs to `incidentPlaqs e`. -/
lemma mem_incidentPlaqs_of_plaqEdge {L : ℕ} [NeZero L]
    (p : (spatialTorus3D L).Plaq) (k : Fin 4) :
    p ∈ incidentPlaqs (plaqEdge (spatialTorus3D L) p k) := by
  rw [incidentPlaqs, List.mem_toFinset]
  rcases p with ⟨⟨x, y, z⟩, plane⟩
  fin_cases plane <;> fin_cases k <;>
    (simp only [plaqEdge, spatialTorus3D, incidentPlaqsList, add_sub_cancel_right];
     first
     | exact List.Mem.head _
     | exact List.Mem.tail _ (List.Mem.head _)
     | exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
     | exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))

/-- All spatial plaquettes touching at least one edge in `A`. -/
def affectedPlaqs {L : ℕ} [NeZero L] (A : Finset (spatialTorus3D L).Edge) :
    Finset (spatialTorus3D L).Plaq :=
  A.biUnion incidentPlaqs

lemma affectedPlaqs_card_le {L : ℕ} [NeZero L] (A : Finset (spatialTorus3D L).Edge) :
    (affectedPlaqs A).card ≤ 4 * A.card := by
  unfold affectedPlaqs
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ e ∈ A, (incidentPlaqs e).card
      ≤ ∑ _e ∈ A, 4 := Finset.sum_le_sum fun e _ => incidentPlaqs_card_le e
    _ = A.card * 4 := by simp
    _ = 4 * A.card := Nat.mul_comm _ _

lemma plaqHolonomy_eq_of_agree_outside_affected {L : ℕ} [NeZero L]
    {A : Finset (spatialTorus3D L).Edge}
    {V V' : SpatialConfig (spatialTorus3D L)} (hagree : ∀ e ∉ A, V' e = V e)
    {p : (spatialTorus3D L).Plaq} (hp : p ∉ affectedPlaqs A) :
    plaqHolonomy (spatialTorus3D L) V' p = plaqHolonomy (spatialTorus3D L) V p := by
  have hnot : ∀ k : Fin 4, plaqEdge (spatialTorus3D L) p k ∉ A := by
    intro k hmem
    exact hp (Finset.mem_biUnion.mpr ⟨plaqEdge (spatialTorus3D L) p k, hmem,
      mem_incidentPlaqs_of_plaqEdge p k⟩)
  have h0 := hagree _ (hnot ⟨0, by omega⟩)
  have h1 := hagree _ (hnot ⟨1, by omega⟩)
  have h2 := hagree _ (hnot ⟨2, by omega⟩)
  have h3 := hagree _ (hnot ⟨3, by omega⟩)
  simp only [plaqEdge] at h0 h1 h2 h3
  unfold plaqHolonomy
  rw [h0, h1, h2, h3]

end PlaquetteIncidence

-- ============================================================================
-- Section 2: Volume-Uniform Transfer-Kernel & Principal-Eigenfunction Oscillation
-- ============================================================================

section VolumeUniformOscillation

/-- The kernel oscillation charges each touched spatial plaquette once. -/
def wilsonFiberExponent {L : ℕ} [NeZero L] (β : ℝ)
    (A : Finset (spatialTorus3D L).Edge) : ℝ :=
  |β| * (2 * (A.card : ℝ) + ((affectedPlaqs A).card : ℝ))

theorem wilsonFiberExponent_le_edgeBound {L : ℕ} [NeZero L] (β : ℝ)
    (A : Finset (spatialTorus3D L).Edge) :
    wilsonFiberExponent β A ≤ 6 * |β| * (A.card : ℝ) := by
  have hcard : ((affectedPlaqs A).card : ℝ) ≤ 4 * (A.card : ℝ) := by
    exact_mod_cast affectedPlaqs_card_le A
  unfold wilsonFiberExponent
  nlinarith only [mul_le_mul_of_nonneg_left hcard (abs_nonneg β)]

/-- Wilson transfer-kernel comparison with the actual affected plaquette count. -/
theorem wilsonTransferKernel_ratio_ge_of_agree_outside_affected {L : ℕ} [NeZero L] (β : ℝ)
    (A : Finset (spatialTorus3D L).Edge)
    (U V V' : SpatialConfig (spatialTorus3D L))
    (hagree : ∀ e ∉ A, V' e = V e) :
    Real.exp (-wilsonFiberExponent β A) * wilsonTransferKernel (spatialTorus3D L) β U V ≤
      wilsonTransferKernel (spatialTorus3D L) β U V' := by
  -- 1. Kinetic action difference: `|K_kin(U, V') - K_kin(U, V)| ≤ 2 * |A|`
  have hkin : |interSliceKinetic (spatialTorus3D L) U V' -
      interSliceKinetic (spatialTorus3D L) U V| ≤ 2 * (A.card : ℝ) := by
    unfold interSliceKinetic
    rw [← Finset.sum_sub_distrib]
    have hsplit : ∑ e : (spatialTorus3D L).Edge,
          (halfReTr (U e * (V' e)⁻¹) - halfReTr (U e * (V e)⁻¹)) =
        ∑ e ∈ A, (halfReTr (U e * (V' e)⁻¹) - halfReTr (U e * (V e)⁻¹)) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ A) fun e _ he => ?_
      rw [hagree e he, sub_self]
    rw [hsplit]
    calc |∑ e ∈ A, (halfReTr (U e * (V' e)⁻¹) - halfReTr (U e * (V e)⁻¹))|
        ≤ ∑ e ∈ A, |halfReTr (U e * (V' e)⁻¹) - halfReTr (U e * (V e)⁻¹)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e ∈ A, (2 : ℝ) := Finset.sum_le_sum fun e _ => by
          have h1 := halfReTr_mem_Icc (U e * (V' e)⁻¹)
          have h2 := halfReTr_mem_Icc (U e * (V e)⁻¹)
          rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      _ = 2 * (A.card : ℝ) := by simp [mul_comm]
  have hsp : |spatialWilsonAction (spatialTorus3D L) V' -
      spatialWilsonAction (spatialTorus3D L) V| ≤ 2 * ((affectedPlaqs A).card : ℝ) := by
    unfold spatialWilsonAction
    rw [← Finset.sum_sub_distrib]
    have hsplit : ∑ p : (spatialTorus3D L).Plaq,
          (halfReTr (plaqHolonomy (spatialTorus3D L) V' p) -
            halfReTr (plaqHolonomy (spatialTorus3D L) V p)) =
        ∑ p ∈ affectedPlaqs A,
          (halfReTr (plaqHolonomy (spatialTorus3D L) V' p) -
            halfReTr (plaqHolonomy (spatialTorus3D L) V p)) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
      rw [plaqHolonomy_eq_of_agree_outside_affected hagree hp, sub_self]
    rw [hsplit]
    calc |∑ p ∈ affectedPlaqs A,
            (halfReTr (plaqHolonomy (spatialTorus3D L) V' p) -
              halfReTr (plaqHolonomy (spatialTorus3D L) V p))|
        ≤ ∑ p ∈ affectedPlaqs A,
            |halfReTr (plaqHolonomy (spatialTorus3D L) V' p) -
              halfReTr (plaqHolonomy (spatialTorus3D L) V p)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ affectedPlaqs A, (2 : ℝ) := Finset.sum_le_sum fun p _ => by
          have h1 := halfReTr_mem_Icc (plaqHolonomy (spatialTorus3D L) V' p)
          have h2 := halfReTr_mem_Icc (plaqHolonomy (spatialTorus3D L) V p)
          rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      _ = 2 * ((affectedPlaqs A).card : ℝ) := by simp [mul_comm]
  unfold wilsonTransferKernel
  have hcombine : Real.exp (-wilsonFiberExponent β A) *
        (Real.exp ((β / 2) * spatialWilsonAction (spatialTorus3D L) U) *
          Real.exp (β * interSliceKinetic (spatialTorus3D L) U V) *
          Real.exp ((β / 2) * spatialWilsonAction (spatialTorus3D L) V)) =
      Real.exp ((β / 2) * spatialWilsonAction (spatialTorus3D L) U +
        β * interSliceKinetic (spatialTorus3D L) U V +
        (β / 2) * spatialWilsonAction (spatialTorus3D L) V -
        wilsonFiberExponent β A) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hR : Real.exp ((β / 2) * spatialWilsonAction (spatialTorus3D L) U) *
        Real.exp (β * interSliceKinetic (spatialTorus3D L) U V') *
        Real.exp ((β / 2) * spatialWilsonAction (spatialTorus3D L) V') =
      Real.exp ((β / 2) * spatialWilsonAction (spatialTorus3D L) U +
        β * interSliceKinetic (spatialTorus3D L) U V' +
        (β / 2) * spatialWilsonAction (spatialTorus3D L) V') := by
    rw [← Real.exp_add, ← Real.exp_add]
  rw [hcombine, hR]
  refine Real.exp_le_exp.mpr ?_
  have h1 : -(2 * |β| * (A.card : ℝ)) ≤
      β * (interSliceKinetic (spatialTorus3D L) U V' -
        interSliceKinetic (spatialTorus3D L) U V) := by
    have habs : |β * (interSliceKinetic (spatialTorus3D L) U V' -
        interSliceKinetic (spatialTorus3D L) U V)| ≤ 2 * |β| * (A.card : ℝ) := by
      rw [abs_mul]
      calc |β| * |interSliceKinetic (spatialTorus3D L) U V' -
              interSliceKinetic (spatialTorus3D L) U V|
          ≤ |β| * (2 * (A.card : ℝ)) := mul_le_mul_of_nonneg_left hkin (abs_nonneg β)
        _ = 2 * |β| * (A.card : ℝ) := by ring
    exact (abs_le.mp habs).1
  have h2 : -(|β| * ((affectedPlaqs A).card : ℝ)) ≤
      (β / 2) * (spatialWilsonAction (spatialTorus3D L) V' -
        spatialWilsonAction (spatialTorus3D L) V) := by
    have habs : |(β / 2) * (spatialWilsonAction (spatialTorus3D L) V' -
        spatialWilsonAction (spatialTorus3D L) V)| ≤ |β| * ((affectedPlaqs A).card : ℝ) := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc |β| / 2 * |spatialWilsonAction (spatialTorus3D L) V' -
              spatialWilsonAction (spatialTorus3D L) V|
          ≤ |β| / 2 * (2 * ((affectedPlaqs A).card : ℝ)) := mul_le_mul_of_nonneg_left hsp (by positivity)
        _ = |β| * ((affectedPlaqs A).card : ℝ) := by ring
    exact (abs_le.mp habs).1
  unfold wilsonFiberExponent
  linarith

/-- **Volume-Uniform Wilson Transfer-Kernel Ratio Bound:**
For ANY `U`, ANY `β : ℝ`, ANY finite edge set `A`, and ANY `V, V'` agreeing everywhere outside `A`:
  `Real.exp (-6 * |β| * (A.card : ℝ)) * wilsonTransferKernel (spatialTorus3D L) β U V`
    `≤ wilsonTransferKernel (spatialTorus3D L) β U V'`.
The exponent `6 * |β| * |A|` is completely independent of `L` and `U`! -/
theorem wilsonTransferKernel_ratio_ge_of_agree_outside {L : ℕ} [NeZero L] (β : ℝ)
    (A : Finset (spatialTorus3D L).Edge)
    (U V V' : SpatialConfig (spatialTorus3D L))
    (hagree : ∀ e ∉ A, V' e = V e) :
    Real.exp (-6 * |β| * (A.card : ℝ)) * wilsonTransferKernel (spatialTorus3D L) β U V ≤
      wilsonTransferKernel (spatialTorus3D L) β U V' := by
  exact (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith only [wilsonFiberExponent_le_edgeBound β A]))
    (wilsonTransferKernel_pos _ _ _ _).le).trans
    (wilsonTransferKernel_ratio_ge_of_agree_outside_affected β A U V V' hagree)

/-- The same affected-plaquette cost controls principal eigenfunction oscillation. -/
theorem principalEigenpair_psi0_ratio_ge_of_agree_outside_affected {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (A : Finset (spatialTorus3D L).Edge)
    (V V' : SpatialConfig (spatialTorus3D L))
    (hagree : ∀ e ∉ A, V' e = V e) :
    Real.exp (-wilsonFiberExponent β A) * E.ψ0 V ≤ E.ψ0 V' := by
  have heigV : ∫ W, wilsonTransferKernel (spatialTorus3D L) β V W * E.ψ0 W
      ∂(sliceHaar (spatialTorus3D L)) = E.r0 * E.ψ0 V :=
    congrFun (congrArg BoundedMeasurableObs.toFun E.eigen) V
  have heigV' : ∫ W, wilsonTransferKernel (spatialTorus3D L) β V' W * E.ψ0 W
      ∂(sliceHaar (spatialTorus3D L)) = E.r0 * E.ψ0 V' :=
    congrFun (congrArg BoundedMeasurableObs.toFun E.eigen) V'
  obtain ⟨Mψ, hMψ⟩ := E.ψ0.bounded'
  have hMψ0 : 0 ≤ Mψ := (abs_nonneg _).trans (hMψ (fun _ => 1))
  set MK := kernelCMax (spatialTorus3D L) |β|
  have hMK0 : 0 ≤ MK := (kernelCMax_pos _ _).le
  have hint : ∀ U : SpatialConfig (spatialTorus3D L),
      Integrable (fun W => wilsonTransferKernel (spatialTorus3D L) β U W * E.ψ0 W)
        (sliceHaar (spatialTorus3D L)) := fun U =>
    Integrable.of_bound
      ((measurable_wilsonTransferKernel_comp (spatialTorus3D L) β measurable_const measurable_id).mul
        E.ψ0.measurable').aestronglyMeasurable
      (MK * Mψ) (Eventually.of_forall fun W => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonTransferKernel_pos _ _ _ _)]
        exact mul_le_mul (wilsonTransferKernel_bounds_abs _ _ _ _).2 (hMψ W) (abs_nonneg _) hMK0)
  have hineq : Real.exp (-wilsonFiberExponent β A) * (E.r0 * E.ψ0 V) ≤ E.r0 * E.ψ0 V' := by
    rw [← heigV, ← heigV', ← integral_const_mul]
    refine integral_mono ((hint V).const_mul _) (hint V') fun W => ?_
    have hK := wilsonTransferKernel_ratio_ge_of_agree_outside_affected β A W V V' hagree
    rw [wilsonTransferKernel_symm (spatialTorus3D L) β W V,
        wilsonTransferKernel_symm (spatialTorus3D L) β W V'] at hK
    have hmul := mul_le_mul_of_nonneg_right hK (E.ψ0_pos W).le
    linarith
  exact le_of_mul_le_mul_left (by linarith : E.r0 * (Real.exp (-wilsonFiberExponent β A) * E.ψ0 V) ≤ E.r0 * E.ψ0 V')
    E.r0_pos

/-- **Volume-Uniform Principal-Eigenfunction Fiber Oscillation Bound:**
From `E.eigen` (`E.r0 * E.ψ0 V = ∫ W, K_β(V, W) * E.ψ0 W`), for ANY `V, V'` agreeing outside `A`:
  `Real.exp (-6 * |β| * (A.card : ℝ)) * E.ψ0 V ≤ E.ψ0 V'`. -/
theorem principalEigenpair_psi0_ratio_ge_of_agree_outside {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (A : Finset (spatialTorus3D L).Edge)
    (V V' : SpatialConfig (spatialTorus3D L))
    (hagree : ∀ e ∉ A, V' e = V e) :
    Real.exp (-6 * |β| * (A.card : ℝ)) * E.ψ0 V ≤ E.ψ0 V' := by
  exact (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith only [wilsonFiberExponent_le_edgeBound β A]))
    (E.ψ0_pos V).le).trans
    (principalEigenpair_psi0_ratio_ge_of_agree_outside_affected E A V V' hagree)

end VolumeUniformOscillation

-- ============================================================================
-- Section 3: Exterior-Conditioned Volume-Uniform 1-Step Doob Escape Bound
-- ============================================================================

section VolumeUniformDoobEscape

/-- Replace coordinates on `A` with `V'` while keeping exterior coordinates `Aᶜ` from `V`. -/
def mergeOn (S : SpatialSlice) (A : Finset S.Edge)
    (V V' : SpatialConfig S) : SpatialConfig S :=
  fun e => if e ∈ A then V' e else V e

private lemma measurable_mergeOn (S : SpatialSlice) (A : Finset S.Edge) :
    Measurable (fun p : SpatialConfig S × SpatialConfig S => mergeOn S A p.1 p.2) := by
  refine measurable_pi_lambda _ fun e => ?_
  by_cases he : e ∈ A
  · have : (fun p : SpatialConfig S × SpatialConfig S => mergeOn S A p.1 p.2 e) =
        fun p => p.2 e := by ext p; simp [mergeOn, he]
    rw [this]; exact (measurable_pi_apply e).comp measurable_snd
  · have : (fun p : SpatialConfig S × SpatialConfig S => mergeOn S A p.1 p.2 e) =
        fun p => p.1 e := by ext p; simp [mergeOn, he]
    rw [this]; exact (measurable_pi_apply e).comp measurable_fst

/-- Exact fiber-resampling identity on `sliceHaar S` (generic in abstract `S : SpatialSlice`):
`∫ V, F V ∂(sliceHaar S) = ∫ V, ∫ V', F (mergeOn S A V V') ∂(sliceHaar S) ∂(sliceHaar S)`. -/
theorem integral_sliceHaar_mergeOn (S : SpatialSlice) (A : Finset S.Edge)
    {F : SpatialConfig S → ℝ} (hF_meas : Measurable F) {M : ℝ} (hF_bd : ∀ V, |F V| ≤ M) :
    ∫ V, F V ∂(sliceHaar S) =
      ∫ V, (∫ V', F (mergeOn S A V V') ∂(sliceHaar S)) ∂(sliceHaar S) := by
  let φ : SpatialConfig S × SpatialConfig S → SpatialConfig S := fun p => mergeOn S A p.1 p.2
  have hφ_meas : Measurable φ := measurable_mergeOn S A
  have hmp : MeasurePreserving φ ((sliceHaar S).prod (sliceHaar S)) (sliceHaar S) := by
    refine ⟨hφ_meas, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hφ_meas (MeasurableSet.univ_pi hs)]
    let s1 : S.Edge → Set SU2Mat := fun e => if e ∈ A then Set.univ else s e
    let s2 : S.Edge → Set SU2Mat := fun e => if e ∈ A then s e else Set.univ
    have hpre : φ ⁻¹' Set.univ.pi s = (Set.univ.pi s1) ×ˢ (Set.univ.pi s2) := by
      ext ⟨V, V'⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, φ, mergeOn, s1, s2]
      constructor
      · intro h
        refine ⟨fun e => ?_, fun e => ?_⟩
        · by_cases he : e ∈ A
          · simp [he]
          · simp only [he, ↓reduceIte]; have h1 := h e; simpa [he] using h1
        · by_cases he : e ∈ A
          · simp only [he, ↓reduceIte]; have h1 := h e; simpa [he] using h1
          · simp [he]
      · rintro ⟨h1, h2⟩ e
        by_cases he : e ∈ A
        · simp only [he, ↓reduceIte]; have h2e := h2 e; simpa [he] using h2e
        · simp only [he, ↓reduceIte]; have h1e := h1 e; simpa [he] using h1e
    rw [hpre, Measure.prod_prod]
    dsimp only [sliceHaar]
    rw [Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    by_cases he : e ∈ A
    · simp [s1, s2, he, measure_univ]
    · simp [s1, s2, he, measure_univ]
  have hint_prod : Integrable (fun p : SpatialConfig S × SpatialConfig S => F (φ p))
      ((sliceHaar S).prod (sliceHaar S)) :=
    Integrable.of_bound (hF_meas.comp hφ_meas).aestronglyMeasurable M
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hF_bd _)
  conv_lhs => rw [← hmp.map_eq]
  rw [integral_map hφ_meas.aemeasurable hF_meas.aestronglyMeasurable, integral_prod _ hint_prod]

/-- Uniform one-step Wilson probability from a lower bound on the Haar
probability of the event on every fiber obtained by resampling the chosen links. -/
theorem doobMarkovOp_indObs_ge_of_haarFiber_lower_affected {L : ℕ} [NeZero L] {β ρ : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (A : Finset (spatialTorus3D L).Edge)
    (G : Set (SpatialConfig (spatialTorus3D L))) (hG : MeasurableSet G)
    (hHaar : ∀ V, ρ ≤ ∫ V', indObs G hG (mergeOn (spatialTorus3D L) A V V')
      ∂(sliceHaar (spatialTorus3D L))) (U : SpatialConfig (spatialTorus3D L)) :
    Real.exp (-2 * wilsonFiberExponent β A) * ρ ≤ doobMarkovOp E (indObs G hG) U := by
  obtain ⟨Mψ, hMψ⟩ := E.ψ0.bounded'
  have hMψ0 : 0 ≤ Mψ := (abs_nonneg _).trans (hMψ (fun _ => 1))
  set MK := kernelCMax (spatialTorus3D L) |β|
  have hMK0 : 0 ≤ MK := (kernelCMax_pos _ _).le
  set F : SpatialConfig (spatialTorus3D L) → ℝ := fun V =>
    wilsonTransferKernel (spatialTorus3D L) β U V * (E.ψ0 V * indObs G hG V)
  have hF_meas : Measurable F :=
    (measurable_wilsonTransferKernel_comp (spatialTorus3D L) β measurable_const measurable_id).mul
      (E.ψ0.measurable'.mul (indObs G hG).measurable')
  have hF_bd : ∀ V, |F V| ≤ MK * Mψ := fun V => by
    dsimp only [F]
    have hind_nn : 0 ≤ indObs G hG V := indObs_nonneg G hG V
    have hind_le : indObs G hG V ≤ 1 := by by_cases hV : V ∈ G <;> simp [indObs_apply, hV]
    rw [abs_mul, abs_mul, abs_of_pos (wilsonTransferKernel_pos _ _ _ _),
      abs_of_pos (E.ψ0_pos V), abs_of_nonneg hind_nn]
    calc wilsonTransferKernel (spatialTorus3D L) β U V * (E.ψ0 V * indObs G hG V)
        ≤ MK * (Mψ * 1) :=
          mul_le_mul (wilsonTransferKernel_bounds_abs _ _ _ _).2
            (mul_le_mul ((le_abs_self _).trans (hMψ V)) hind_le hind_nn hMψ0)
            (mul_nonneg (E.ψ0_pos V).le hind_nn) hMK0
      _ = MK * Mψ := by ring
  -- Apply exterior-conditioned fiber resampling `mergeOn`
  have hnum_lb : Real.exp (-2 * wilsonFiberExponent β A) *
      ρ * (E.r0 * E.ψ0 U) ≤
      ∫ V, F V ∂(sliceHaar (spatialTorus3D L)) := by
    rw [integral_sliceHaar_mergeOn (spatialTorus3D L) A hF_meas hF_bd]
    have hpt_inner : ∀ V : SpatialConfig (spatialTorus3D L),
        Real.exp (-2 * wilsonFiberExponent β A) *
          (wilsonTransferKernel (spatialTorus3D L) β U V * E.ψ0 V) *
          ρ ≤
        ∫ V', F (mergeOn (spatialTorus3D L) A V V') ∂(sliceHaar (spatialTorus3D L)) := by
      intro V
      let c := Real.exp (-2 * wilsonFiberExponent β A) *
        (wilsonTransferKernel (spatialTorus3D L) β U V * E.ψ0 V)
      have hc : 0 ≤ c := mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (wilsonTransferKernel_pos _ _ _ _).le (E.ψ0_pos V).le)
      calc
        _ ≤ c * ∫ V', indObs G hG (mergeOn (spatialTorus3D L) A V V')
            ∂(sliceHaar (spatialTorus3D L)) := mul_le_mul_of_nonneg_left (hHaar V) hc
        _ = ∫ V', c * indObs G hG (mergeOn (spatialTorus3D L) A V V')
            ∂(sliceHaar (spatialTorus3D L)) := (integral_const_mul _ _).symm
        _ ≤ _ := by
          have hi :
              Integrable (fun V' => indObs G hG (mergeOn (spatialTorus3D L) A V V'))
                (sliceHaar (spatialTorus3D L)) := by
            refine Integrable.of_bound ((indObs G hG).measurable'.comp
              ((measurable_mergeOn (spatialTorus3D L) A).comp
                (measurable_const.prodMk measurable_id))).aestronglyMeasurable 1 ?_
            exact Eventually.of_forall fun V' => by
              by_cases hV' : mergeOn (spatialTorus3D L) A V V' ∈ G <;>
                simp [indObs_apply, hV']
          refine integral_mono (hi.const_mul _)
            (Integrable.of_bound
              (hF_meas.comp ((measurable_mergeOn (spatialTorus3D L) A).comp
                (measurable_const.prodMk measurable_id))).aestronglyMeasurable
              (MK * Mψ) (Eventually.of_forall fun V' => by rw [Real.norm_eq_abs]; exact hF_bd _))
            fun V' => ?_
          have hagree_out : ∀ e ∉ A, mergeOn (spatialTorus3D L) A V V' e = V e := fun e he => by
            simp [mergeOn, he]
          have hK_ge := wilsonTransferKernel_ratio_ge_of_agree_outside_affected β A U V
            (mergeOn (spatialTorus3D L) A V V') hagree_out
          have hψ_ge := principalEigenpair_psi0_ratio_ge_of_agree_outside_affected E A V
            (mergeOn (spatialTorus3D L) A V V') hagree_out
          dsimp only [F]
          have hprod : Real.exp (-2 * wilsonFiberExponent β A) *
                (wilsonTransferKernel (spatialTorus3D L) β U V * E.ψ0 V) ≤
              wilsonTransferKernel (spatialTorus3D L) β U (mergeOn (spatialTorus3D L) A V V') *
                E.ψ0 (mergeOn (spatialTorus3D L) A V V') := by
            have hexp : Real.exp (-2 * wilsonFiberExponent β A) =
                Real.exp (-wilsonFiberExponent β A) * Real.exp (-wilsonFiberExponent β A) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hexp]
            calc Real.exp (-wilsonFiberExponent β A) * Real.exp (-wilsonFiberExponent β A) *
                  (wilsonTransferKernel (spatialTorus3D L) β U V * E.ψ0 V)
                = (Real.exp (-wilsonFiberExponent β A) * wilsonTransferKernel (spatialTorus3D L) β U V) *
                  (Real.exp (-wilsonFiberExponent β A) * E.ψ0 V) := by ring
              _ ≤ wilsonTransferKernel (spatialTorus3D L) β U (mergeOn (spatialTorus3D L) A V V') *
                  E.ψ0 (mergeOn (spatialTorus3D L) A V V') :=
                  mul_le_mul hK_ge hψ_ge (mul_nonneg (Real.exp_pos _).le (E.ψ0_pos V).le)
                    (wilsonTransferKernel_pos _ _ _ _).le
          have hmul := mul_le_mul_of_nonneg_right hprod
            (indObs_nonneg G hG (mergeOn (spatialTorus3D L) A V V'))
          linarith
    have heigU : ∫ V, wilsonTransferKernel (spatialTorus3D L) β U V * E.ψ0 V
        ∂(sliceHaar (spatialTorus3D L)) = E.r0 * E.ψ0 U :=
      congrFun (congrArg BoundedMeasurableObs.toFun E.eigen) U
    have hL_outer : Real.exp (-2 * wilsonFiberExponent β A) *
          ρ * (E.r0 * E.ψ0 U) =
        ∫ V, Real.exp (-2 * wilsonFiberExponent β A) *
          (wilsonTransferKernel (spatialTorus3D L) β U V * E.ψ0 V) *
          ρ ∂(sliceHaar (spatialTorus3D L)) := by
      rw [← heigU, integral_mul_const, integral_const_mul]; ring
    rw [hL_outer]
    have hint_L : Integrable (fun V => Real.exp (-2 * wilsonFiberExponent β A) *
        (wilsonTransferKernel (spatialTorus3D L) β U V * E.ψ0 V) *
        ρ) (sliceHaar (spatialTorus3D L)) :=
      ((Integrable.of_bound
        ((measurable_wilsonTransferKernel_comp (spatialTorus3D L) β measurable_const measurable_id).mul
          E.ψ0.measurable').aestronglyMeasurable
        (MK * Mψ) (Eventually.of_forall fun V => by
          dsimp only [Pi.mul_apply, id_eq]
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonTransferKernel_pos _ _ _ _)]
          exact mul_le_mul (wilsonTransferKernel_bounds_abs _ _ _ _).2 (hMψ V) (abs_nonneg _) hMK0)).const_mul _).mul_const _
    have hint_R : Integrable (fun V => ∫ V', F (mergeOn (spatialTorus3D L) A V V')
        ∂(sliceHaar (spatialTorus3D L))) (sliceHaar (spatialTorus3D L)) :=
      (Integrable.of_bound (hF_meas.comp (measurable_mergeOn (spatialTorus3D L) A)).aestronglyMeasurable
        (MK * Mψ) (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hF_bd _)).integral_prod_left
    exact integral_mono hint_L hint_R hpt_inner
  -- Divide by `E.r0 * E.ψ0 U > 0`
  have hdoob_eq : doobMarkovOp E (indObs G hG) U =
      (∫ V, F V ∂(sliceHaar (spatialTorus3D L))) / (E.r0 * E.ψ0 U) := by
    change E.r0⁻¹ * (E.ψ0 U)⁻¹ * ∫ V, F V ∂(sliceHaar (spatialTorus3D L)) = _
    rw [div_eq_inv_mul, mul_inv]
  rw [hdoob_eq, le_div_iff₀ (mul_pos E.r0_pos (E.ψ0_pos U))]
  exact hnum_lb


/-- The edge-count bound follows from at most four incident plaquettes per link. -/
theorem doobMarkovOp_indObs_ge_of_haarFiber_lower {L : ℕ} [NeZero L] {β ρ : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (A : Finset (spatialTorus3D L).Edge)
    (G : Set (SpatialConfig (spatialTorus3D L))) (hG : MeasurableSet G)
    (hHaar : ∀ V, ρ ≤ ∫ V', indObs G hG (mergeOn (spatialTorus3D L) A V V')
      ∂(sliceHaar (spatialTorus3D L))) (U : SpatialConfig (spatialTorus3D L)) :
    Real.exp (-12 * |β| * (A.card : ℝ)) * ρ ≤ doobMarkovOp E (indObs G hG) U := by
  by_cases hρ : 0 ≤ ρ
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (by linarith only [wilsonFiberExponent_le_edgeBound β A])) hρ).trans
      (doobMarkovOp_indObs_ge_of_haarFiber_lower_affected E A G hG hHaar U)
  · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (le_of_not_ge hρ)).trans
      (doobMarkovOp_nonneg E (indObs_nonneg G hG) U)

/-- Locality on the entire resampled set makes the Haar fiber probability equal
to the unconditional product Haar probability of the event. -/
theorem doobMarkovOp_indObs_ge_volumeUniform {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (A : Finset (spatialTorus3D L).Edge)
    (G : Set (SpatialConfig (spatialTorus3D L))) (hG : MeasurableSet G)
    (hG_loc : ∀ V V', (∀ e ∈ A, V' e = V e) → (V' ∈ G ↔ V ∈ G))
    (U : SpatialConfig (spatialTorus3D L)) :
    Real.exp (-12 * |β| * (A.card : ℝ)) * (sliceHaar (spatialTorus3D L) G).toReal ≤
      doobMarkovOp E (indObs G hG) U := by
  apply doobMarkovOp_indObs_ge_of_haarFiber_lower E A G hG _ U
  intro V
  have hind (V' : SpatialConfig (spatialTorus3D L)) :
      indObs G hG (mergeOn (spatialTorus3D L) A V V') = indObs G hG V' := by
    have hiff := hG_loc V' (mergeOn (spatialTorus3D L) A V V')
      (fun e he => by simp [mergeOn, he])
    by_cases hV' : V' ∈ G
    · simp [indObs_apply, hV', hiff.mpr hV']
    · have hm : mergeOn (spatialTorus3D L) A V V' ∉ G := fun h => hV' (hiff.mp h)
      simp [indObs_apply, hV', hm]
  simp_rw [hind, indObs_apply]
  rw [integral_indicator hG, setIntegral_const, smul_eq_mul, mul_one]
  rfl

/-- Resampling the first edge of a physical plaquette gives exactly Haar
holonomy for every fixed exterior, because the other three edges are distinct. -/
theorem measurePreserving_plaqHolonomy_merge_singleton {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) (p : (spatialTorus3D L).Plaq) (V : SpatialConfig (spatialTorus3D L)) :
    MeasurePreserving
      (fun W => plaqHolonomy (spatialTorus3D L)
        (mergeOn (spatialTorus3D L) {(spatialTorus3D L).p0 p} V W) p)
      (sliceHaar (spatialTorus3D L)) su2Haar := by
  classical
  let S := spatialTorus3D L
  obtain ⟨h01,h02,h03,_,_,_⟩ :=
    MathIR.YM.R2ZeroModeH2RawKineticDefectLBBridge.spatialTorus3D_plaq_edges_distinct hL p
  let a := V (S.p1 p) * (V (S.p2 p))⁻¹ * (V (S.p3 p))⁻¹
  have heval : MeasurePreserving (fun W : SpatialConfig S => W (S.p0 p)) (sliceHaar S) su2Haar := by
    refine ⟨measurable_pi_apply _, ?_⟩
    change (Measure.pi fun _ : S.Edge => su2Haar).map (Function.eval (S.p0 p)) = su2Haar
    rw [Measure.pi_map_eval]
    simp
  have hmap : (fun W => plaqHolonomy S (mergeOn S {S.p0 p} V W) p) =
      (fun g => g * a) ∘ (fun W : SpatialConfig S => W (S.p0 p)) := by
    funext W
    simp [plaqHolonomy, mergeOn, S, h01.symm, h02.symm, h03.symm, a, mul_assoc]
  change MeasurePreserving (fun W => plaqHolonomy S (mergeOn S {S.p0 p} V W) p)
    (sliceHaar S) su2Haar
  rw [hmap]
  exact (measurePreserving_mul_right su2Haar a).comp heval

/-- The actual one-step Wilson conditional probability of any measurable
plaquette holonomy event controls its Haar probability at a one-link cost. -/
theorem doobMarkovOp_indObs_ge_single_plaquette {L : ℕ} [NeZero L] {β : ℝ}
    (hL : 2 ≤ L) (E : PrincipalEigenpair (spatialTorus3D L) β)
    (p : (spatialTorus3D L).Plaq) (C : Set SU2Mat) (hC : MeasurableSet C)
    (U : SpatialConfig (spatialTorus3D L)) :
    Real.exp (-12 * |β|) * (su2Haar C).toReal ≤
      doobMarkovOp E (indObs ((fun V => plaqHolonomy (spatialTorus3D L) V p) ⁻¹' C)
        ((measurable_plaqHolonomy _ p) hC)) U := by
  let S := spatialTorus3D L
  let G := (fun V => plaqHolonomy S V p) ⁻¹' C
  have hG : MeasurableSet G := (measurable_plaqHolonomy _ p) hC
  have h := doobMarkovOp_indObs_ge_of_haarFiber_lower (ρ := (su2Haar C).toReal)
    E {S.p0 p} G hG (fun V => ?_) U
  · simpa only [Finset.card_singleton, Nat.cast_one, mul_one, G, S] using h
  · let F := fun W => plaqHolonomy S (mergeOn S {S.p0 p} V W) p
    have hF : MeasurePreserving F (sliceHaar S) su2Haar :=
      measurePreserving_plaqHolonomy_merge_singleton hL p V
    have hind : (fun W => indObs G hG (mergeOn S {S.p0 p} V W)) =
        (fun W => C.indicator (fun _ => (1 : ℝ)) (F W)) := by
      funext W
      by_cases hW : F W ∈ C
      · have hW' : mergeOn S {S.p0 p} V W ∈ G := hW
        simp [indObs_apply, hW, hW']
      · have hW' : mergeOn S {S.p0 p} V W ∉ G := hW
        simp [indObs_apply, hW, hW']
    rw [hind]
    have hm : Measurable (C.indicator (fun _ : SU2Mat => (1 : ℝ))) :=
      measurable_const.indicator hC
    have hmap := integral_map (μ := sliceHaar S) hF.measurable.aemeasurable
      (f := C.indicator (fun _ => (1 : ℝ)))
      hm.aestronglyMeasurable
    rw [hF.map_eq] at hmap
    rw [← hmap, integral_indicator hC, setIntegral_const, smul_eq_mul, mul_one]
    exact le_rfl

/-- Locality lemma: `wilsonPlaqSetGoodSlice L (Q : Set _) ε` depends ONLY on links in `plaqSetEdges Q`. -/
lemma wilsonPlaqSetGoodSlice_depends_only_on_plaqSetEdges {L : ℕ} [NeZero L]
    (Q : Finset (spatialTorus3D L).Plaq) (ε : ℝ) :
    ∀ V V', (∀ e ∈ plaqSetEdges Q, V' e = V e) →
      (V' ∈ wilsonPlaqSetGoodSlice L (Q : Set (spatialTorus3D L).Plaq) ε ↔
        V ∈ wilsonPlaqSetGoodSlice L (Q : Set (spatialTorus3D L).Plaq) ε) := by
  intro V V' hagree
  have hhol : ∀ q ∈ Q, plaqHolonomy (spatialTorus3D L) V' q = plaqHolonomy (spatialTorus3D L) V q := by
    intro q hq
    have h0 := hagree _ (plaqEdge_mem_plaqSetEdges hq ⟨0, by omega⟩)
    have h1 := hagree _ (plaqEdge_mem_plaqSetEdges hq ⟨1, by omega⟩)
    have h2 := hagree _ (plaqEdge_mem_plaqSetEdges hq ⟨2, by omega⟩)
    have h3 := hagree _ (plaqEdge_mem_plaqSetEdges hq ⟨3, by omega⟩)
    simp only [plaqEdge] at h0 h1 h2 h3
    unfold plaqHolonomy; rw [h0, h1, h2, h3]
  constructor
  · intro h q hq
    have hq' : q ∈ Q := hq
    rw [← hhol q hq']; exact h q hq
  · intro h q hq
    have hq' : q ∈ Q := hq
    rw [hhol q hq']; exact h q hq

/-- **Volume-Uniform `killedLambdaK` Lower Bound for ANY Finite Plaquette Set `Q`**
(applies identically to `centeredCollarExteriorPlaqs L B_blk m s j r` AND any buffered support `Q_buf`):
  `(1 / 4) * Real.exp (-12 * |β| * ((plaqSetEdges Q).card : ℝ)) * (sliceHaar (spatialTorus3D L) G).toReal`
    `≤ killedLambdaK E (wilsonPlaqSetGoodExterior L (Q : Set _) ε)ᶜ`. -/
theorem killedLambdaK_ge_volumeUniform_of_plaqSet {L : ℕ} [NeZero L] {β ε : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Q : Finset (spatialTorus3D L).Plaq)
    (hbad_pos : 0 < (threeSliceLaw E).real
      (wilsonPlaqSetGoodExterior L (Q : Set (spatialTorus3D L).Plaq) ε)ᶜ) :
    (1 / 4 : ℝ) * Real.exp (-12 * |β| * ((plaqSetEdges Q).card : ℝ)) *
        (sliceHaar (spatialTorus3D L)
          (wilsonPlaqSetGoodSlice L (Q : Set (spatialTorus3D L).Plaq) ε)).toReal ≤
      killedLambdaK E (wilsonPlaqSetGoodExterior L (Q : Set (spatialTorus3D L).Plaq) ε)ᶜ := by
  let G : Set (SpatialConfig (spatialTorus3D L)) :=
    wilsonPlaqSetGoodSlice L (Q : Set (spatialTorus3D L).Plaq) ε
  have hG : MeasurableSet G := by
    have hset : G = ⋂ q ∈ (Q : Set (spatialTorus3D L).Plaq),
        {U : SpatialConfig (spatialTorus3D L) |
          1 - halfReTr (plaqHolonomy (spatialTorus3D L) U q) ≤ ε} := by
      ext U; simp [G, wilsonPlaqSetGoodSlice]
    rw [hset]
    refine MeasurableSet.biInter (Set.to_countable _) fun q _ => ?_
    have hc : Continuous (fun U : SpatialConfig (spatialTorus3D L) =>
        1 - halfReTr (plaqHolonomy (spatialTorus3D L) U q)) := by
      refine continuous_const.sub (continuous_halfReTr.comp ?_)
      unfold plaqHolonomy
      exact (((continuous_apply ((spatialTorus3D L).p0 q)).mul
        (continuous_apply ((spatialTorus3D L).p1 q))).mul
        (continuous_inv.comp (continuous_apply ((spatialTorus3D L).p2 q)))).mul
        (continuous_inv.comp (continuous_apply ((spatialTorus3D L).p3 q)))
    exact (isClosed_le hc continuous_const).measurableSet
  set q_u := Real.exp (-12 * |β| * ((plaqSetEdges Q).card : ℝ)) *
    (sliceHaar (spatialTorus3D L) G).toReal
  have hq0 : 0 ≤ q_u := mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
  have hq1 : q_u ≤ 1 := by
    have hexp : Real.exp (-12 * |β| * ((plaqSetEdges Q).card : ℝ)) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have hnn : 0 ≤ 12 * |β| * ((plaqSetEdges Q).card : ℝ) := by positivity
      linarith
    have hhaar : (sliceHaar (spatialTorus3D L) G).toReal ≤ 1 := by
      have hle : sliceHaar (spatialTorus3D L) G ≤ 1 := by
        simpa [measure_univ] using
          measure_mono (μ := sliceHaar (spatialTorus3D L)) (Set.subset_univ G)
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
    calc q_u ≤ 1 * 1 := mul_le_mul hexp hhaar ENNReal.toReal_nonneg zero_le_one
      _ = 1 := one_mul 1
  have hesc : ∀ U, q_u ≤ doobMarkovOp E (indObs Gᶜᶜ hG.compl.compl) U := fun U => by
    have hcc : indObs Gᶜᶜ hG.compl.compl = indObs G hG := by ext V; simp [indObs_apply]
    rw [hcc]
    exact doobMarkovOp_indObs_ge_volumeUniform E (plaqSetEdges Q) G hG
      (wilsonPlaqSetGoodSlice_depends_only_on_plaqSetEdges Q ε) U
  have hpre : (wilsonPlaqSetGoodExterior L (Q : Set (spatialTorus3D L).Plaq) ε)ᶜ = Y0 ⁻¹' Gᶜ := rfl
  have hres := killedLambdaK_ge_of_oneStep_doob_escape E Gᶜ hG.compl
    (by rwa [← hpre]) hq0 hq1 hesc
  rw [hpre]
  have hrew : (1 / 4 : ℝ) * Real.exp (-12 * |β| * ((plaqSetEdges Q).card : ℝ)) *
      (sliceHaar (spatialTorus3D L) G).toReal = q_u / 4 := by dsimp only [q_u]; ring
  rw [hrew]
  exact hres.1.trans hres.2

end VolumeUniformDoobEscape

-- ============================================================================
-- Section 4: Exact Asymptotically Free Trajectory Exponent Audit (`seq 3885`)
-- ============================================================================

section AsymptoticFreedomAudit

/-- The one-loop spacing exponent is below the local fiber exponent for support size at least four. -/
lemma afExponent_lt_48 : afExponent < 48 := by
  unfold afExponent
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi0 : 0 < Real.pi := Real.pi_pos
  nlinarith

/-- **EXACT ASYMPTOTICALLY FREE TRAJECTORY VERDICT (`seq 3885`):**
For each fixed edge count `n ≥ 4`, scale `Λ > 0`, constant `c_H ≥ 0` (such as a
fixed local Haar mass `μ_Haar(G)`), and sequence `β_k → +∞`:
  `(Real.exp (-12 * |β k| * (n : ℝ)) * c_H) / afSpacing Λ (β k) → 0`.
This compares the displayed local lower bound to `a(β)`. An improved estimate could use
a sharper one-step bound or a multistep local relaxation estimate. -/
theorem oneStep_localFiber_bound_div_afSpacing_tendsto_zero
    {Λ c_H : ℝ} (hΛ : 0 < Λ) (hcH : 0 ≤ c_H) {n : ℕ} (hn : 4 ≤ n)
    (β : ℕ → ℝ) (hβ_top : Tendsto β atTop atTop) :
    Tendsto (fun k => (Real.exp (-12 * |β k| * (n : ℝ)) * c_H) / afSpacing Λ (β k))
      atTop (𝓝 0) := by
  have hn_cast : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set δ := 12 * (n : ℝ) - afExponent
  have hδ : 0 < δ := by linarith [afExponent_lt_48]
  have hub : ∀ᶠ k in atTop,
      (Real.exp (-12 * |β k| * (n : ℝ)) * c_H) / afSpacing Λ (β k) ≤
        (Λ * c_H) * Real.exp (-(δ * β k)) := by
    filter_upwards [hβ_top.eventually (eventually_ge_atTop (0 : ℝ))] with k hk
    have ha_inv : (afSpacing Λ (β k))⁻¹ = Λ * Real.exp (afExponent * β k) := by
      rw [afSpacing_eq, mul_inv, inv_inv, neg_mul, Real.exp_neg, inv_inv]
    rw [abs_of_nonneg hk, div_eq_mul_inv, ha_inv]
    have hmerge : Real.exp (-12 * β k * (n : ℝ)) * c_H * (Λ * Real.exp (afExponent * β k)) =
        (Λ * c_H) * Real.exp (-(δ * β k)) := by
      have hexp : Real.exp (-12 * β k * (n : ℝ)) * Real.exp (afExponent * β k) =
          Real.exp (-(δ * β k)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [δ]; ring
      calc Real.exp (-12 * β k * (n : ℝ)) * c_H * (Λ * Real.exp (afExponent * β k))
          = (Λ * c_H) * (Real.exp (-12 * β k * (n : ℝ)) * Real.exp (afExponent * β k)) := by ring
        _ = (Λ * c_H) * Real.exp (-(δ * β k)) := by rw [hexp]
    linarith
  have hnn : ∀ᶠ k in atTop,
      0 ≤ (Real.exp (-12 * |β k| * (n : ℝ)) * c_H) / afSpacing Λ (β k) := by
    filter_upwards with k
    have ha_pos : 0 < afSpacing Λ (β k) := by
      rw [afSpacing_eq]; exact mul_pos (inv_pos.mpr hΛ) (Real.exp_pos _)
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le hcH) ha_pos.le
  have htend : Tendsto (fun k => (Λ * c_H) * Real.exp (-(δ * β k))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => δ * β k) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hδ hβ_top
    simpa [mul_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (Λ * c_H)
  exact squeeze_zero' hnn hub htend

end AsymptoticFreedomAudit

end

end MathIR.YM.SU2VolumeUniformLocalDoobEscape

#print axioms MathIR.YM.SU2VolumeUniformLocalDoobEscape.plaqSetEdges_card_le
#print axioms MathIR.YM.SU2VolumeUniformLocalDoobEscape.affectedPlaqs_card_le
#print axioms MathIR.YM.SU2VolumeUniformLocalDoobEscape.wilsonTransferKernel_ratio_ge_of_agree_outside
#print axioms MathIR.YM.SU2VolumeUniformLocalDoobEscape.principalEigenpair_psi0_ratio_ge_of_agree_outside
#print axioms MathIR.YM.SU2VolumeUniformLocalDoobEscape.measurePreserving_plaqHolonomy_merge_singleton
#print axioms MathIR.YM.SU2VolumeUniformLocalDoobEscape.doobMarkovOp_indObs_ge_single_plaquette
#print axioms MathIR.YM.SU2VolumeUniformLocalDoobEscape.doobMarkovOp_indObs_ge_volumeUniform
#print axioms MathIR.YM.SU2VolumeUniformLocalDoobEscape.killedLambdaK_ge_volumeUniform_of_plaqSet
#print axioms MathIR.YM.SU2VolumeUniformLocalDoobEscape.afExponent_lt_48
#print axioms MathIR.YM.SU2VolumeUniformLocalDoobEscape.oneStep_localFiber_bound_div_afSpacing_tendsto_zero

#print axioms MathIR.YM.SU2VolumeUniformLocalDoobEscape.wilsonFiberExponent_le_edgeBound
#print axioms MathIR.YM.SU2VolumeUniformLocalDoobEscape.wilsonTransferKernel_ratio_ge_of_agree_outside_affected
#print axioms MathIR.YM.SU2VolumeUniformLocalDoobEscape.principalEigenpair_psi0_ratio_ge_of_agree_outside_affected
#print axioms MathIR.YM.SU2VolumeUniformLocalDoobEscape.doobMarkovOp_indObs_ge_of_haarFiber_lower_affected
