/-
  MathIR/YM/SU2PeriodicTemporalWindingClusterTraceBridge.lean
  -----------------------------------------------------------
  CONSTRUCTIVE PERIODIC TEST (dispatch `seq 3470` / `seq 3484`, normalization review `seq 3483`,
  2026-12-02): Exact Trivial-Holonomy & Seam-Gauge-Projected Cyclic Kernel Normalization,
  Conditional Free-Energy Split Interface, Pure-Arithmetic Tube Rate, Bare Plaquette Mark,
  and Product-Bound Divergence on `R = L` (`leanprover/lean4:v4.32.0`, targeted Mathlib imports
  only, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero warnings,
  standard axioms `[propext, Classical.choice, Quot.sound]` only).

  Companion report: `proofs/reports/YM_TEMPORAL_WINDING_CLUSTER_TRACE_2026_12_02.md`.

  Explicit separation of what IS kernel-checked vs. what is a conditional assumption interface
  or written (per `seq 3483` P1–P7 & `seq 3484`):

  1. **Exact Cyclic Kernel Normalization on Actual `wilsonTransferKernel` (KERNEL-CHECKED):**
     - **Trivial-temporal-holonomy cyclic kernel integral with every temporal link set to `1`.
       For `R ≥ 2`, `SU2PhysicalTransferOperatorTraceBridge` identifies it with `Tr_full(T^R)`.**
       - `trivialHolonomyPeriodicAction S R U`, `trivialHolonomyCyclicTraceIntegral S β R`,
         `trivialHolonomyCyclicKernelIntegral S β R`.
       - `trivialHolonomyKernelProduct_eq_exp_action`: pointwise `∏_t K(U_t, U_{t+1}) =
         exp(β · trivialHolonomyPeriodicAction S R U)` (`1/2 + 1/2 = 1` on every spatial
         plaquette via `t ↦ t + 1` on `Fin R`; zero `e^{c R L³}` offset).
       - `trivialHolonomyCyclicTraceIntegral_eq_kernelIntegral` & `trivialHolonomyCyclicKernelIntegral_pos`.
     - **Seam-gauge cyclic kernel integral, with `g : S.Site → SU2Mat` integrated at the seam.
       The all-links Wilson identity is proved in `SU2PeriodicTemporalGaugeHaarPushforwardBridge`.
       The Hilbert-space trace for `R ≥ 2` is proved in `SU2PhysicalTransferOperatorTraceBridge`.**
       - `seamGaugePeriodicAction S R g U`: replaces the cyclic closing link `U 0` in the last
         temporal slab by `gaugeAct S g (U 0)`.
       - `seamGaugeKernelProduct_eq_exp_action`: proves exact `1/2 + 1/2 = 1` on every spatial
         plaquette (using `spatialWilsonAction_gauge_invariant S g (U 0)`), giving
         `∏_{t : Fin R} K(U_t, next_g(t)) = exp(β · seamGaugePeriodicAction S R g U)`.
       - `seamGaugeProjectedCyclicTraceIntegral_eq_kernelIntegral` (positivity of the seam
         integral is `full4DPeriodicWilsonPartition_pos` composed with the identity in
         `SU2PeriodicTemporalGaugeHaarPushforwardBridge`; no `_pos` lemma is stated here).
     - `torus3D_plaq_and_edge_counts`: `3 L³` spatial + `3 L³` temporal = `6 L³` plaquettes/slice.

  2. **Conditional Free-Energy Split Assumption Interface (ZERO Cluster Content Kernel-Checked):**
     - `FreeEnergySplitAssumptions L Z` (`Z` an arbitrary positive function of `R`): **assumption interface equivalent to the target bound**
       (taking `f_bulk := f_inf`, `Δ_tail := 0`, `W_wind := log Z - R f_inf` recovers the bound
       directly). No polymer, cluster, winding, or activity object is constructed here.
     - `log_normalized_cyclic_integral_eq_winding_sub_tail`, `abs_log_normalized_cyclic_integral_le`,
       `tendsto_free_energy_per_slice_eq_f_inf` (shows `(1/R) log Z_triv(R) → f_inf` from the
       assumed split; does NOT identify `f_inf` with `log λ₀` of `transferOp`),
       `normalized_cyclic_integral_le_exp_cube_decay`, `isotropic_excTrace_tendsto_zero`.

  3. **Pure-Arithmetic Projected-Sector Tube Rate, Bare Plaquette Mark & Eigenbasis Composition:**
     - `su2ProjectedTubeWeight μ β := (μ * su2Activity β) ^ 4` (`su2ProjectedTubeWeight_lt_one` for
       `0 < β < 4 / μ`): **pure real arithmetic only** (`μ` is a free parameter, not tied to
       `D.q`), associated with a heuristic projected-sector tube count. Seam integration is expected to
       suppress single `1 × R` static-charge strips, which may contribute at order `u^R` in the
       unprojected sector.
     - `plaquetteMarkObs L p` (`plaquetteMarkObs_abs_le_one`, `plaquetteMarkObs_gaugeInvariant`):
       **bare, unrenormalized lattice-unit test** (`|f U| ≤ 1`, gauge-invariant so it lives in
       the `P_phys` sector). Passing from `|f| ≤ 1` to `col w i = ‖A ψ_i‖² ≤ 1` on an orthonormal
       eigenbasis is written, not formalized here.
     - `perGram_firstDiff_le_of_cluster_bound`: **eigenbasis-level hypothesis composition**
       composing `BridgeTwoPeriodicFirstDifference.perGram_firstDiff_le_bounded` with an assumed
       `hCluster` bound on abstract `E` (does NOT link `trivialHolonomyCyclicKernelIntegral` or
       `seamGaugeProjectedCyclicKernelIntegral` to `Zth E R` of `transferOp`).

  4. **Divergence of One Specific Product Bound on `R = L` (KERNEL-CHECKED):**
     - `product_bound_diverges_isotropic`: proves `q^(L - 2) * exp(c L³) → +∞` as `L → ∞` for
       any `c > 0`, `0 < q < 1` (showing that this specific extensive-trace × spectral-radius
       product bound diverges on `R = L`; does not claim every spectral-radius route fails).

  classification: derived_lemma (exact cyclic kernel normalization for trivial-holonomy and
    seam-gauge-projected integrals, conditional free-energy split interface, and real-analysis
    helpers).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - **Temporal-gauge Haar pushforward:** the downstream module
    `SU2PeriodicTemporalGaugeHaarPushforwardBridge` proves the original all-links Wilson integral
    equals the seam integral.
  - **Operator traces:** the downstream module `SU2PhysicalTransferOperatorTraceBridge` proves
    the diagonal-sum identities for `R ≥ 2` and the trace inequality for `β ≥ 0` or even
    `R ≥ 2`. The downstream `SU2PhysicalTransferEigenbasisBridge` identifies the normalized
    physical trace with `Zth E R` for `β ≥ 0` and `R ≥ 2`. The `R = 1` trace and
    `f_inf = log λ₀` remain open.
  - **Constructive periodic cluster expansion (written, open):** `FreeEnergySplitAssumptions` is
    an assumption interface equivalent to the target bound (zero cluster, winding, or activity
    content is kernel-checked). Proving it on the actual 4D `SU(2)` Haar integral requires:
    (i) all-representation/higher-valence Haar contractions, (ii) accounting for connected
    clusters too large to lift injectively from the periodic time circle `ℤ/Rℤ` (even with
    net-zero homology), (iii) 4D closed-surface animal counting + Kotecký–Preiss Ursell
    convergence, and (iv) tracking the convergent cluster activity window independently of the
    transfer-gap window.
  - Strong-coupling / fixed-lattice-spacing test only; bare unrenormalized marks only (not
    renormalized composite words, whose norms diverge as `a → 0`).
  - Does NOT establish the continuum limit (`β → ∞`) or the 4D continuum Yang–Mills mass gap.
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.CanonicalTransferOperatorVacuum
import MathIR.YM.SU2WilsonCharacterPolymerExpansionBridge
import MathIR.YM.BridgeTwoPeriodicFirstDifference

set_option maxHeartbeats 600000
set_option autoImplicit false

open scoped BigOperators
open MeasureTheory Filter Topology
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2WilsonCharacterPolymerExpansionBridge
open MathIR.YM.BridgeTwoMarkedThermalToVacuum
open MathIR.YM.BridgeTwoPeriodicFirstDifference

namespace MathIR.YM.SU2PeriodicTemporalWindingClusterTrace

noncomputable section

-- ============================================================================
-- Section 1: Exact Cyclic Kernel Normalization on Actual `wilsonTransferKernel`
--            (1A: Trivial-Holonomy Unprojected; 1B: Seam-Gauge Projected)
-- ============================================================================

section CanonicalTraceNormalization

variable {S : SpatialSlice}

/-- Unprojected trivial-temporal-holonomy `R`-slice periodic Wilson action on
`Fin R → SpatialConfig S` (all temporal links forced to `1`, i.e., Polyakov loops = `1`). -/
def trivialHolonomyPeriodicAction (S : SpatialSlice) (R : ℕ) [NeZero R]
    (U : Fin R → SpatialConfig S) : ℝ :=
  ∑ t : Fin R, (spatialWilsonAction S (U t) + interSliceKinetic S (U t) (U (t + 1)))

/-- **Exact pointwise normalization for the trivial-temporal-holonomy cyclic kernel product
(`1/2 + 1/2 = 1`, zero `e^{c R L³}` offset):**
`∏ t : Fin R, wilsonTransferKernel S β (U t) (U (t + 1)) = exp(β · trivialHolonomyPeriodicAction S R U)`. -/
theorem trivialHolonomyKernelProduct_eq_exp_action (S : SpatialSlice) (β : ℝ) (R : ℕ) [NeZero R]
    (U : Fin R → SpatialConfig S) :
    (∏ t : Fin R, wilsonTransferKernel S β (U t) (U (t + 1))) =
      Real.exp (β * trivialHolonomyPeriodicAction S R U) := by
  have hfac : ∀ t : Fin R,
      wilsonTransferKernel S β (U t) (U (t + 1)) =
        Real.exp ((β / 2) * spatialWilsonAction S (U t) +
          β * interSliceKinetic S (U t) (U (t + 1)) +
          (β / 2) * spatialWilsonAction S (U (t + 1))) := by
    intro t
    unfold wilsonTransferKernel
    rw [← Real.exp_add, ← Real.exp_add]
  simp_rw [hfac]
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hshift : ∑ t : Fin R, (β / 2) * spatialWilsonAction S (U (t + 1)) =
      ∑ t : Fin R, (β / 2) * spatialWilsonAction S (U t) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin R))
      (fun t : Fin R => (β / 2) * spatialWilsonAction S (U t))
  rw [hshift]
  unfold trivialHolonomyPeriodicAction
  rw [Finset.mul_sum]
  have hcombine :
      (∑ t : Fin R, (β / 2) * spatialWilsonAction S (U t)) +
        (∑ t : Fin R, (β / 2) * spatialWilsonAction S (U t)) =
      ∑ t : Fin R, β * spatialWilsonAction S (U t) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring
  have hkin : ∑ t : Fin R, β * (spatialWilsonAction S (U t) + interSliceKinetic S (U t) (U (t + 1))) =
      (∑ t : Fin R, β * spatialWilsonAction S (U t)) +
        (∑ t : Fin R, β * interSliceKinetic S (U t) (U (t + 1))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring
  linarith

/-- Product Haar measure on `R` periodic spatial slices `(SpatialConfig S)^R`. -/
def periodicSliceHaar (S : SpatialSlice) (R : ℕ) : Measure (Fin R → SpatialConfig S) :=
  Measure.pi (fun _ : Fin R => sliceHaar S)

instance (S : SpatialSlice) (R : ℕ) : IsProbabilityMeasure (periodicSliceHaar S R) := by
  unfold periodicSliceHaar; infer_instance

/-- Unprojected trivial-temporal-holonomy cyclic kernel integral (`Tr_full(T^R)` in kernel form,
NOT the gauge-invariant periodic Wilson partition function). -/
def trivialHolonomyCyclicTraceIntegral (S : SpatialSlice) (β : ℝ) (R : ℕ) [NeZero R] : ℝ :=
  ∫ U : Fin R → SpatialConfig S,
    (∏ t : Fin R, wilsonTransferKernel S β (U t) (U (t + 1))) ∂(periodicSliceHaar S R)

/-- Unprojected trivial-temporal-holonomy exponential integral on `(SpatialConfig S)^R`. -/
def trivialHolonomyCyclicKernelIntegral (S : SpatialSlice) (β : ℝ) (R : ℕ) [NeZero R] : ℝ :=
  ∫ U : Fin R → SpatialConfig S,
    Real.exp (β * trivialHolonomyPeriodicAction S R U) ∂(periodicSliceHaar S R)

/-- Exact equality of the trivial-holonomy cyclic kernel product integral and exponential integral. -/
theorem trivialHolonomyCyclicTraceIntegral_eq_kernelIntegral (S : SpatialSlice) (β : ℝ)
    (R : ℕ) [NeZero R] :
    trivialHolonomyCyclicTraceIntegral S β R = trivialHolonomyCyclicKernelIntegral S β R := by
  unfold trivialHolonomyCyclicTraceIntegral trivialHolonomyCyclicKernelIntegral
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  exact trivialHolonomyKernelProduct_eq_exp_action S β R U

/-- Strict positivity of `trivialHolonomyCyclicKernelIntegral S β R`. -/
theorem trivialHolonomyCyclicKernelIntegral_pos (S : SpatialSlice) (β : ℝ) (R : ℕ) [NeZero R] :
    0 < trivialHolonomyCyclicKernelIntegral S β R := by
  rw [← trivialHolonomyCyclicTraceIntegral_eq_kernelIntegral]
  unfold trivialHolonomyCyclicTraceIntegral
  have hlo : ∀ U : Fin R → SpatialConfig S,
      (kernelCMin S |β|) ^ R ≤ ∏ t : Fin R, wilsonTransferKernel S β (U t) (U (t + 1)) := by
    intro U
    calc (kernelCMin S |β|) ^ R
        = ∏ _t : Fin R, kernelCMin S |β| := by simp
      _ ≤ ∏ t : Fin R, wilsonTransferKernel S β (U t) (U (t + 1)) :=
          Finset.prod_le_prod (fun _ _ => (kernelCMin_pos S |β|).le)
            (fun t _ => (wilsonTransferKernel_bounds_abs S β (U t) (U (t + 1))).1)
  have hhi : ∀ U : Fin R → SpatialConfig S,
      |∏ t : Fin R, wilsonTransferKernel S β (U t) (U (t + 1))| ≤ (kernelCMax S |β|) ^ R := by
    intro U
    rw [abs_of_pos (Finset.prod_pos fun t _ => wilsonTransferKernel_pos S β (U t) (U (t + 1)))]
    calc ∏ t : Fin R, wilsonTransferKernel S β (U t) (U (t + 1))
        ≤ ∏ _t : Fin R, kernelCMax S |β| :=
          Finset.prod_le_prod (fun t _ => (wilsonTransferKernel_pos S β (U t) (U (t + 1))).le)
            (fun t _ => (wilsonTransferKernel_bounds_abs S β (U t) (U (t + 1))).2)
      _ = (kernelCMax S |β|) ^ R := by simp
  have hmeas : Measurable (fun U : Fin R → SpatialConfig S =>
      ∏ t : Fin R, wilsonTransferKernel S β (U t) (U (t + 1))) := by
    have haux : ∀ (s : Finset (Fin R)),
        Measurable (fun U : Fin R → SpatialConfig S =>
          ∏ t ∈ s, wilsonTransferKernel S β (U t) (U (t + 1))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp only [Finset.prod_empty]; exact measurable_const
      | @insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact (measurable_wilsonTransferKernel_comp S β
          (measurable_pi_apply a) (measurable_pi_apply (a + 1))).mul ih
    exact haux Finset.univ
  have hint : Integrable (fun U : Fin R → SpatialConfig S =>
      ∏ t : Fin R, wilsonTransferKernel S β (U t) (U (t + 1))) (periodicSliceHaar S R) :=
    Integrable.of_bound hmeas.aestronglyMeasurable ((kernelCMax S |β|) ^ R)
      (Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact hhi U)
  have hge : (kernelCMin S |β|) ^ R ≤
      ∫ U : Fin R → SpatialConfig S,
        (∏ t : Fin R, wilsonTransferKernel S β (U t) (U (t + 1))) ∂(periodicSliceHaar S R) := by
    calc (kernelCMin S |β|) ^ R
        = ∫ _U : Fin R → SpatialConfig S, (kernelCMin S |β|) ^ R ∂(periodicSliceHaar S R) := by
          rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ U : Fin R → SpatialConfig S,
            (∏ t : Fin R, wilsonTransferKernel S β (U t) (U (t + 1))) ∂(periodicSliceHaar S R) :=
          integral_mono (integrable_const _) hint hlo
  exact lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) R) hge

-- ----------------------------------------------------------------------------
-- Section 1B: Cyclic Kernel Integral with a Seam Gauge Variable
-- ----------------------------------------------------------------------------

/-- Next-slice configuration on the periodic time circle with seam gauge twist `g` at the
closing boundary `t + 1 = 0`. The temporal-gauge change of variables in
`SU2PeriodicTemporalGaugeHaarPushforwardBridge` produces this seam variable. -/
def seamNextSlice (S : SpatialSlice) (R : ℕ) [NeZero R]
    (g : S.Site → SU2Mat) (U : Fin R → SpatialConfig S) (t : Fin R) : SpatialConfig S :=
  if t + 1 = 0 then gaugeAct S g (U 0) else U (t + 1)

/-- Seam-gauge-projected `R`-slice periodic Wilson action: same spatial action on every slice
(by gauge invariance of `spatialWilsonAction`), and `gaugeAct S g (U 0)` on the closing seam. -/
def seamGaugePeriodicAction (S : SpatialSlice) (R : ℕ) [NeZero R]
    (g : S.Site → SU2Mat) (U : Fin R → SpatialConfig S) : ℝ :=
  ∑ t : Fin R, (spatialWilsonAction S (U t) + interSliceKinetic S (U t) (seamNextSlice S R g U t))

/-- **Exact pointwise normalization for the seam-gauge-projected cyclic kernel product:**
By `spatialWilsonAction_gauge_invariant`, the `1/2 + 1/2 = 1` cancellation on every spatial
plaquette holds identically EVEN WITH the seam gauge twist `g` on the closing slice! -/
theorem seamGaugeKernelProduct_eq_exp_action (S : SpatialSlice) (β : ℝ) (R : ℕ) [NeZero R]
    (g : S.Site → SU2Mat) (U : Fin R → SpatialConfig S) :
    (∏ t : Fin R, wilsonTransferKernel S β (U t) (seamNextSlice S R g U t)) =
      Real.exp (β * seamGaugePeriodicAction S R g U) := by
  have hfac : ∀ t : Fin R,
      wilsonTransferKernel S β (U t) (seamNextSlice S R g U t) =
        Real.exp ((β / 2) * spatialWilsonAction S (U t) +
          β * interSliceKinetic S (U t) (seamNextSlice S R g U t) +
          (β / 2) * spatialWilsonAction S (U (t + 1))) := by
    intro t
    unfold wilsonTransferKernel
    rw [← Real.exp_add, ← Real.exp_add]
    have hsp : spatialWilsonAction S (seamNextSlice S R g U t) = spatialWilsonAction S (U (t + 1)) := by
      unfold seamNextSlice
      split_ifs with h
      · rw [h, spatialWilsonAction_gauge_invariant]
      · rfl
    rw [hsp]
  simp_rw [hfac]
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hshift : ∑ t : Fin R, (β / 2) * spatialWilsonAction S (U (t + 1)) =
      ∑ t : Fin R, (β / 2) * spatialWilsonAction S (U t) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin R))
      (fun t : Fin R => (β / 2) * spatialWilsonAction S (U t))
  rw [hshift]
  unfold seamGaugePeriodicAction
  rw [Finset.mul_sum]
  have hcombine :
      (∑ t : Fin R, (β / 2) * spatialWilsonAction S (U t)) +
        (∑ t : Fin R, (β / 2) * spatialWilsonAction S (U t)) =
      ∑ t : Fin R, β * spatialWilsonAction S (U t) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring
  have hkin : ∑ t : Fin R, β * (spatialWilsonAction S (U t) +
        interSliceKinetic S (U t) (seamNextSlice S R g U t)) =
      (∑ t : Fin R, β * spatialWilsonAction S (U t)) +
        (∑ t : Fin R, β * interSliceKinetic S (U t) (seamNextSlice S R g U t)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring
  linarith

/-- Product Haar measure on seam gauge transformations `S.Site → SU2Mat`. -/
def seamGaugeHaar (S : SpatialSlice) : Measure (S.Site → SU2Mat) :=
  Measure.pi (fun _ : S.Site => su2Haar)

instance (S : SpatialSlice) : IsProbabilityMeasure (seamGaugeHaar S) := by
  unfold seamGaugeHaar; infer_instance

/-- Seam-gauge-projected cyclic kernel integral (integrating the seam Polyakov variable `g`
over `seamGaugeHaar S`). See `SU2PhysicalTransferOperatorTraceBridge` for its operator-trace
identification for `R ≥ 2`. -/
def seamGaugeProjectedCyclicTraceIntegral (S : SpatialSlice) (β : ℝ) (R : ℕ) [NeZero R] : ℝ :=
  ∫ g : S.Site → SU2Mat,
    (∫ U : Fin R → SpatialConfig S,
      (∏ t : Fin R, wilsonTransferKernel S β (U t) (seamNextSlice S R g U t))
      ∂(periodicSliceHaar S R)) ∂(seamGaugeHaar S)

/-- Seam-gauge-projected exponential integral on `(S.Site → SU2Mat) × (SpatialConfig S)^R`. -/
def seamGaugeProjectedCyclicKernelIntegral (S : SpatialSlice) (β : ℝ) (R : ℕ) [NeZero R] : ℝ :=
  ∫ g : S.Site → SU2Mat,
    (∫ U : Fin R → SpatialConfig S,
      Real.exp (β * seamGaugePeriodicAction S R g U)
      ∂(periodicSliceHaar S R)) ∂(seamGaugeHaar S)

/-- **Exact normalization for the seam-gauge-projected cyclic kernel integral**
(zero `e^{c R L³}` offset). -/
theorem seamGaugeProjectedCyclicTraceIntegral_eq_kernelIntegral (S : SpatialSlice) (β : ℝ)
    (R : ℕ) [NeZero R] :
    seamGaugeProjectedCyclicTraceIntegral S β R = seamGaugeProjectedCyclicKernelIntegral S β R := by
  unfold seamGaugeProjectedCyclicTraceIntegral seamGaugeProjectedCyclicKernelIntegral
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  exact seamGaugeKernelProduct_eq_exp_action S β R g U

/-- Exact plaquette count per time slice on `spatialTorus3D L`:
`3 L³` spatial plaquettes + `3 L³` temporal plaquettes = `6 L³` total plaquettes per slice. -/
theorem torus3D_plaq_and_edge_counts (L : ℕ) [NeZero L] :
    Fintype.card (spatialTorus3D L).Plaq = 3 * L ^ 3 ∧
    Fintype.card (spatialTorus3D L).Edge = 3 * L ^ 3 ∧
    Fintype.card (spatialTorus3D L).Plaq + Fintype.card (spatialTorus3D L).Edge = 6 * L ^ 3 := by
  have hp : Fintype.card (spatialTorus3D L).Plaq = 3 * L ^ 3 := by
    change Fintype.card ((Fin L × Fin L × Fin L) × Fin 3) = 3 * L ^ 3
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  have he : Fintype.card (spatialTorus3D L).Edge = 3 * L ^ 3 := by
    change Fintype.card ((Fin L × Fin L × Fin L) × Fin 3) = 3 * L ^ 3
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  exact ⟨hp, he, by omega⟩

end CanonicalTraceNormalization

-- ============================================================================
-- Section 2: Conditional Free-Energy Split Assumption Interface
--            (Equivalent to the Target Bound — ZERO Cluster Content Proved)
-- ============================================================================

section FreeEnergySplitInterface

/-- **Conditional Free-Energy Split Assumption Interface** for any positive `R`-indexed
cyclic integral `Z : (R : ℕ) → [NeZero R] → ℝ` (e.g., `trivialHolonomyCyclicKernelIntegral`
or `seamGaugeProjectedCyclicKernelIntegral`) at spatial side `L`.

**IMPORTANT SCOPE NOTE (`seq 3483` P3 / `seq 3484`):**
This structure is an **assumption interface equivalent to the target bound** (setting
`f_bulk := f_inf`, `Δ_tail := 0`, `W_wind := log Z - R f_inf` recovers the bound directly).
NO cluster, polymer, winding, or activity object is defined or proved here. Proving an
instance on the actual 4D `SU(2)` Haar integral remains open and must account for:
(i) connected clusters too large to lift injectively from `ℤ/Rℤ` (even with net-zero homology),
and (ii) tracking the convergent cluster activity window independently of the transfer-gap window. -/
structure FreeEnergySplitAssumptions (L : ℕ) [NeZero L]
    (Z : (R : ℕ) → [NeZero R] → ℝ) where
  hZ_pos : ∀ (R : ℕ) [NeZero R], 0 < Z R
  f_inf : ℝ
  f_bulk : ℕ → ℝ
  Δ_tail : ℕ → ℝ
  W_wind : ℕ → ℝ
  q : ℝ
  C₁ : ℝ
  C₂ : ℝ
  hq_nonneg : 0 ≤ q
  hq_lt_one : q < 1
  hC₁_nonneg : 0 ≤ C₁
  hC₂_nonneg : 0 ≤ C₂
  hbulk_split : ∀ R : ℕ, 1 ≤ R → f_inf = f_bulk R + Δ_tail R
  hlogZ_eq : ∀ (R : ℕ) [NeZero R], Real.log (Z R) = (R : ℝ) * f_bulk R + W_wind R
  hW_bound : ∀ R : ℕ, 1 ≤ R → |W_wind R| ≤ C₁ * (L : ℝ) ^ 3 * q ^ R
  hTail_bound : ∀ R : ℕ, 1 ≤ R → |Δ_tail R| ≤ C₂ * (L : ℝ) ^ 3 * q ^ R

/-- Algebraic identity for the assumed split: `log(Z R / exp(R f_inf)) = W_wind R - R Δ_tail R`. -/
theorem log_normalized_cyclic_integral_eq_winding_sub_tail {L : ℕ} [NeZero L]
    {Z : (R : ℕ) → [NeZero R] → ℝ} (D : FreeEnergySplitAssumptions L Z) (R : ℕ) [NeZero R] :
    Real.log (Z R / Real.exp ((R : ℝ) * D.f_inf)) = D.W_wind R - (R : ℝ) * D.Δ_tail R := by
  have hR1 : 1 ≤ R := Nat.pos_of_ne_zero (NeZero.ne R)
  rw [Real.log_div (D.hZ_pos R).ne' (Real.exp_pos _).ne', Real.log_exp, D.hlogZ_eq R,
    D.hbulk_split R hR1]
  ring

/-- Direct upper bound from the assumed split:
`|log(Z R / exp(R f_inf))| ≤ (C₁ + C₂ * R) * L³ * q^R`. -/
theorem abs_log_normalized_cyclic_integral_le {L : ℕ} [NeZero L]
    {Z : (R : ℕ) → [NeZero R] → ℝ} (D : FreeEnergySplitAssumptions L Z) (R : ℕ) [NeZero R] :
    |Real.log (Z R / Real.exp ((R : ℝ) * D.f_inf))| ≤
      (D.C₁ + D.C₂ * (R : ℝ)) * (L : ℝ) ^ 3 * D.q ^ R := by
  have hR1 : 1 ≤ R := Nat.pos_of_ne_zero (NeZero.ne R)
  rw [log_normalized_cyclic_integral_eq_winding_sub_tail D R]
  have hW := D.hW_bound R hR1
  have hT := D.hTail_bound R hR1
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  calc |D.W_wind R - (R : ℝ) * D.Δ_tail R|
      ≤ |D.W_wind R| + |(R : ℝ) * D.Δ_tail R| := abs_sub _ _
    _ = |D.W_wind R| + (R : ℝ) * |D.Δ_tail R| := by rw [abs_mul, abs_of_nonneg hR0]
    _ ≤ D.C₁ * (L : ℝ) ^ 3 * D.q ^ R + (R : ℝ) * (D.C₂ * (L : ℝ) ^ 3 * D.q ^ R) :=
        add_le_add hW (mul_le_mul_of_nonneg_left hT hR0)
    _ = (D.C₁ + D.C₂ * (R : ℝ)) * (L : ℝ) ^ 3 * D.q ^ R := by ring

/-- Free-energy limit from the assumed split: `(1 / R) log(Z R) → f_inf` as `R → ∞`.
Note (`seq 3483` P2): this does NOT independently identify `f_inf` with `log λ₀` of `transferOp`;
that identification requires the separate operator-trace / eigenbasis limit `(1/R) log ∑ λ_i^R → log λ₀`. -/
theorem tendsto_free_energy_per_slice_eq_f_inf {L : ℕ} [NeZero L]
    {Z : (R : ℕ) → [NeZero R] → ℝ} (D : FreeEnergySplitAssumptions L Z) :
    Tendsto (fun R : ℕ =>
        if hR : R = 0 then D.f_inf
        else
          haveI : NeZero R := ⟨hR⟩
          Real.log (Z R) / (R : ℝ))
      atTop (𝓝 D.f_inf) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hq0 : Tendsto (fun R : ℕ => ((D.C₁ + D.C₂) * (L : ℝ) ^ 3) * D.q ^ R) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one D.hq_nonneg D.hq_lt_one).const_mul
      ((D.C₁ + D.C₂) * (L : ℝ) ^ 3)
  rw [Metric.tendsto_atTop] at hq0
  obtain ⟨N, hN⟩ := hq0 ε hε
  refine ⟨max N 1, fun R hR => ?_⟩
  have hR1 : 1 ≤ R := le_trans (le_max_right N 1) hR
  have hRne : R ≠ 0 := by omega
  haveI : NeZero R := ⟨hRne⟩
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr (by omega)
  have hRN : N ≤ R := le_trans (le_max_left N 1) hR
  simp only [hRne, ↓reduceDIte, Real.dist_eq]
  have hdiff : Real.log (Z R) / (R : ℝ) - D.f_inf =
      (D.W_wind R - (R : ℝ) * D.Δ_tail R) / (R : ℝ) := by
    rw [D.hlogZ_eq R, D.hbulk_split R hR1]
    field_simp [hRpos.ne']
    ring
  rw [hdiff, abs_div, abs_of_pos hRpos]
  have hnum : |D.W_wind R - (R : ℝ) * D.Δ_tail R| ≤
      (D.C₁ + D.C₂ * (R : ℝ)) * (L : ℝ) ^ 3 * D.q ^ R := by
    rw [← log_normalized_cyclic_integral_eq_winding_sub_tail D R]
    exact abs_log_normalized_cyclic_integral_le D R
  have hdiv_le : |D.W_wind R - (R : ℝ) * D.Δ_tail R| / (R : ℝ) ≤
      ((D.C₁ + D.C₂) * (L : ℝ) ^ 3) * D.q ^ R := by
    rw [div_le_iff₀ hRpos]
    have hR_ge1 : (1 : ℝ) ≤ R := by exact_mod_cast hR1
    have hL3 : 0 ≤ (L : ℝ) ^ 3 := by positivity
    have hqR : 0 ≤ D.q ^ R := pow_nonneg D.hq_nonneg R
    calc |D.W_wind R - (R : ℝ) * D.Δ_tail R|
        ≤ (D.C₁ + D.C₂ * (R : ℝ)) * (L : ℝ) ^ 3 * D.q ^ R := hnum
      _ ≤ (D.C₁ * (R : ℝ) + D.C₂ * (R : ℝ)) * (L : ℝ) ^ 3 * D.q ^ R := by
          gcongr; nlinarith [D.hC₁_nonneg]
      _ = ((D.C₁ + D.C₂) * (L : ℝ) ^ 3) * D.q ^ R * (R : ℝ) := by ring
  have hlt := hN R hRN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
    have := D.hC₁_nonneg; have := D.hC₂_nonneg; have := D.hq_nonneg; positivity)] at hlt
  linarith

/-- Elementary absorption of the linear factor `R` into a slightly larger geometric rate `q' > q`. -/
lemma nat_mul_pow_le_const_mul_pow {q q' : ℝ} (hq : 0 ≤ q) (hqq' : q < q') (R : ℕ) :
    (R : ℝ) * q ^ R ≤ (q' / (q' - q)) * q' ^ R := by
  have hq'pos : 0 < q' := lt_of_le_of_lt hq hqq'
  have hdiff_pos : 0 < q' - q := sub_pos.mpr hqq'
  by_cases hq0 : q = 0
  · subst hq0
    cases R with
    | zero => simp [div_self hq'pos.ne']
    | succ n =>
      rw [zero_pow (Nat.succ_ne_zero n), mul_zero]
      positivity
  · have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
    set δ : ℝ := (q' - q) / q
    have hδpos : 0 < δ := div_pos hdiff_pos hqpos
    have hbernoulli : 1 + (R : ℝ) * δ ≤ (1 + δ) ^ R :=
      one_add_mul_le_pow (by linarith) R
    have h1d : 1 + δ = q' / q := by simp only [δ]; field_simp [hqpos.ne']; ring
    rw [h1d, div_pow] at hbernoulli
    have hmul : (R : ℝ) * δ * q ^ R ≤ q' ^ R := by
      have h1 : (R : ℝ) * δ ≤ q' ^ R / q ^ R := by linarith
      exact (le_div_iff₀ (pow_pos hqpos R)).mp h1
    have hscale : (R : ℝ) * q ^ R ≤ (q / (q' - q)) * q' ^ R := by
      have hrew : (R : ℝ) * δ * q ^ R = ((q' - q) / q) * ((R : ℝ) * q ^ R) := by
        simp only [δ]; ring
      rw [hrew] at hmul
      calc (R : ℝ) * q ^ R
          = (q / (q' - q)) * (((q' - q) / q) * ((R : ℝ) * q ^ R)) := by
            field_simp [hqpos.ne', hdiff_pos.ne']
        _ ≤ (q / (q' - q)) * q' ^ R := mul_le_mul_of_nonneg_left hmul (div_pos hqpos hdiff_pos).le
    calc (R : ℝ) * q ^ R
        ≤ (q / (q' - q)) * q' ^ R := hscale
      _ ≤ (q' / (q' - q)) * q' ^ R :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hqq'.le hdiff_pos.le)
            (pow_nonneg hq'pos.le R)

/-- Absorbing the linear `R` factor into `(q')^R` (`q' ∈ (q, 1)`):
`log(Z R / exp(R f_inf)) ≤ C · L³ · (q')^R` and `Z R / exp(R f_inf) - 1 ≤ exp(C · L³ · (q')^R) - 1`. -/
theorem normalized_cyclic_integral_le_exp_cube_decay {L : ℕ} [NeZero L]
    {Z : (R : ℕ) → [NeZero R] → ℝ} (D : FreeEnergySplitAssumptions L Z)
    {q' : ℝ} (hqq' : D.q < q') (R : ℕ) [NeZero R] :
    let C := D.C₁ + D.C₂ * (q' / (q' - D.q))
    Real.log (Z R / Real.exp ((R : ℝ) * D.f_inf)) ≤ C * (L : ℝ) ^ 3 * q' ^ R ∧
    Z R / Real.exp ((R : ℝ) * D.f_inf) - 1 ≤ Real.exp (C * (L : ℝ) ^ 3 * q' ^ R) - 1 := by
  intro C
  have hq'pos : 0 < q' := lt_of_le_of_lt D.hq_nonneg hqq'
  have hlog_le : Real.log (Z R / Real.exp ((R : ℝ) * D.f_inf)) ≤ C * (L : ℝ) ^ 3 * q' ^ R := by
    have h1 := (abs_le.mp (abs_log_normalized_cyclic_integral_le D R)).2
    have hq_pow : D.q ^ R ≤ q' ^ R := pow_le_pow_left₀ D.hq_nonneg hqq'.le R
    have hR_pow := nat_mul_pow_le_const_mul_pow D.hq_nonneg hqq' R
    have hL3 : 0 ≤ (L : ℝ) ^ 3 := by positivity
    calc Real.log (Z R / Real.exp ((R : ℝ) * D.f_inf))
        ≤ (D.C₁ + D.C₂ * (R : ℝ)) * (L : ℝ) ^ 3 * D.q ^ R := h1
      _ = D.C₁ * (L : ℝ) ^ 3 * D.q ^ R + D.C₂ * (L : ℝ) ^ 3 * ((R : ℝ) * D.q ^ R) := by ring
      _ ≤ D.C₁ * (L : ℝ) ^ 3 * q' ^ R +
            D.C₂ * (L : ℝ) ^ 3 * ((q' / (q' - D.q)) * q' ^ R) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hq_pow (mul_nonneg D.hC₁_nonneg hL3)
          · exact mul_le_mul_of_nonneg_left hR_pow (mul_nonneg D.hC₂_nonneg hL3)
      _ = C * (L : ℝ) ^ 3 * q' ^ R := by dsimp only [C]; ring
  refine ⟨hlog_le, ?_⟩
  have hpos : 0 < Z R / Real.exp ((R : ℝ) * D.f_inf) := div_pos (D.hZ_pos R) (Real.exp_pos _)
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log hpos] at hexp
  linarith

/-- Isotropic (`R = L`) real-analysis limit: `exp(C · L³ · (q')^L) - 1 → 0` as `L → ∞`
for any `C : ℝ` and `0 ≤ q' < 1`. -/
theorem isotropic_excTrace_tendsto_zero {C q' : ℝ} (hq0 : 0 ≤ q') (hq1 : q' < 1) :
    Tendsto (fun L : ℕ => Real.exp (C * (L : ℝ) ^ 3 * q' ^ L) - 1) atTop (𝓝 0) := by
  have hpoly : Tendsto (fun L : ℕ => (L : ℝ) ^ 3 * q' ^ L) atTop (𝓝 0) := by
    by_cases hqzero : q' = 0
    · subst hqzero
      refine tendsto_atTop_of_eventually_const (i₀ := 1) fun L hL => ?_
      rw [zero_pow (by omega), mul_zero]
    · have hqpos : 0 < q' := lt_of_le_of_ne hq0 (Ne.symm hqzero)
      set s : ℝ := q' ^ (1 / 3 : ℝ)
      have hspos : 0 < s := Real.rpow_pos_of_pos hqpos _
      have hs_lt : s < 1 := Real.rpow_lt_one hq0 hq1 (by norm_num)
      set s' : ℝ := (s + 1) / 2
      have hss' : s < s' := by dsimp only [s']; linarith
      have hs'lt : s' < 1 := by dsimp only [s']; linarith
      have hs'0 : 0 ≤ s' := by dsimp only [s']; linarith
      have hs3 : s ^ 3 = q' := by
        dsimp only [s]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq0]
        norm_num
      have hbound : ∀ L : ℕ, (L : ℝ) ^ 3 * q' ^ L ≤ ((s' / (s' - s)) ^ 3) * (s' ^ 3) ^ L := by
        intro L
        have h1 := nat_mul_pow_le_const_mul_pow hspos.le hss' L
        have hcube : ((L : ℝ) * s ^ L) ^ 3 ≤ ((s' / (s' - s)) * s' ^ L) ^ 3 :=
          pow_le_pow_left₀ (by positivity) h1 3
        calc (L : ℝ) ^ 3 * q' ^ L
            = (L : ℝ) ^ 3 * (s ^ 3) ^ L := by rw [hs3]
          _ = ((L : ℝ) * s ^ L) ^ 3 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm L 3]
          _ ≤ ((s' / (s' - s)) * s' ^ L) ^ 3 := hcube
          _ = ((s' / (s' - s)) ^ 3) * (s' ^ 3) ^ L := by
              rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm L 3]
      have hs'3_lt : s' ^ 3 < 1 := by
        have h1 : s' ^ 3 < 1 ^ 3 := pow_lt_pow_left₀ hs'lt hs'0 (by norm_num)
        simpa using h1
      have hlim_hi : Tendsto (fun L : ℕ => ((s' / (s' - s)) ^ 3) * (s' ^ 3) ^ L) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hs'3_lt).const_mul
          ((s' / (s' - s)) ^ 3)
      exact squeeze_zero (fun L => by positivity) hbound hlim_hi
  have hmul : Tendsto (fun L : ℕ => C * ((L : ℝ) ^ 3 * q' ^ L)) atTop (𝓝 0) := by
    simpa using hpoly.const_mul C
  have hrew : (fun L : ℕ => Real.exp (C * (L : ℝ) ^ 3 * q' ^ L) - 1) =
      fun L : ℕ => Real.exp (C * ((L : ℝ) ^ 3 * q' ^ L)) - 1 := by
    funext L; ring_nf
  rw [hrew]
  have hexp : Tendsto (fun L : ℕ => Real.exp (C * ((L : ℝ) ^ 3 * q' ^ L))) atTop (𝓝 (Real.exp 0)) :=
    (Real.continuous_exp.tendsto 0).comp hmul
  simpa [Real.exp_zero] using hexp.sub_const (1 : ℝ)

end FreeEnergySplitInterface

-- ============================================================================
-- Section 3: Pure-Arithmetic Projected Tube Rate, Bare Plaquette Mark &
--            Eigenbasis-Level Hypothesis Composition
-- ============================================================================

section StrongCouplingTubeAndBoundedMark

/-- **Pure-arithmetic** projected-sector tube weight `(μ · su2Activity β)^4` (`μ` is a free
entropy parameter, not tied to `D.q`). A heuristic projected-sector count uses a four-plaquette-section tube and expects seam
integration to suppress open `1 × R` static-charge strips, which may appear at order `u^R`
in the full trace. -/
def su2ProjectedTubeWeight (μ β : ℝ) : ℝ :=
  (μ * su2Activity β) ^ 4

theorem su2ProjectedTubeWeight_lt_one {μ β : ℝ} (hμ : 0 < μ) (hβ : 0 < β) (hβ_small : β < 4 / μ) :
    su2ProjectedTubeWeight μ β < 1 := by
  unfold su2ProjectedTubeWeight
  have hu := su2Activity_lt_div_four hβ
  have hprod : μ * su2Activity β < 1 := by
    calc μ * su2Activity β
        < μ * (β / 4) := mul_lt_mul_of_pos_left hu hμ
      _ < μ * ((4 / μ) / 4) := mul_lt_mul_of_pos_left (by linarith) hμ
      _ = 1 := by field_simp [hμ.ne']
  have hnn : 0 ≤ μ * su2Activity β := mul_nonneg hμ.le (su2Activity_pos hβ).le
  have h4 : (μ * su2Activity β) ^ 4 < 1 ^ 4 := pow_lt_pow_left₀ hprod hnn (by norm_num)
  simpa using h4

/-- **Bare, unrenormalized lattice-unit single-plaquette `SU(2)` mark**
`U ↦ halfReTr(plaqHolonomy U p)`: bounded (`|f U| ≤ 1`) and gauge-invariant (living in the
`P_phys` sector). Passing from `|f| ≤ 1` to `col w i = ‖A ψ_i‖² ≤ 1` on an orthonormal
eigenbasis is written, not formalized here. -/
def plaquetteMarkObs (L : ℕ) [NeZero L] (p : (spatialTorus3D L).Plaq) :
    BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)) where
  toFun U := halfReTr (plaqHolonomy (spatialTorus3D L) U p)
  measurable' := continuous_halfReTr.measurable.comp (measurable_plaqHolonomy _ p)
  bounded' := ⟨1, fun _U => abs_le.mpr (halfReTr_mem_Icc _)⟩

theorem plaquetteMarkObs_abs_le_one (L : ℕ) [NeZero L] (p : (spatialTorus3D L).Plaq)
    (U : SpatialConfig (spatialTorus3D L)) :
    |plaquetteMarkObs L p U| ≤ 1 :=
  abs_le.mpr (halfReTr_mem_Icc _)

theorem plaquetteMarkObs_gaugeInvariant (L : ℕ) [NeZero L] (p : (spatialTorus3D L).Plaq) :
    IsGaugeInvariantObs (spatialTorus3D L) (plaquetteMarkObs L p) :=
  fun g U => halfReTr_plaqHolonomy_gauge_invariant (spatialTorus3D L) g U p

/-- **Eigenbasis-level hypothesis composition** with `BridgeTwoPeriodicFirstDifference.perGram_firstDiff_le_bounded`:
composes an assumed `hCluster` bound on abstract `excZ E R i₀` with `perGram_firstDiff_le_bounded`.
The canonical unmarked spectral identification for the normalized seam integral is supplied by
`SU2PhysicalTransferEigenbasisBridge` for `β ≥ 0` and `R ≥ 2`. -/
theorem perGram_firstDiff_le_of_cluster_bound {ι : Type*} [DecidableEq ι]
    (E : ι → ℝ) (w : ι → ι → ℝ) (hw : ∀ j i, 0 ≤ w j i)
    (hE : ∀ i, 0 ≤ E i) {i₀ : ι} (hE0 : E i₀ = 0) {M : ℝ} (hM : 0 ≤ M)
    (hgap : ∀ i, i ≠ i₀ → M ≤ E i) {K : ℝ} (hK : ∀ i, col w i ≤ K)
    {R t s Θ C q : ℝ} {L : ℕ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hZΘ_ge : 1 ≤ Zth E Θ)
    (hZ : Summable fun i => Real.exp (-(R * E i)))
    (h0 : Summable (coef E w R))
    (h1 : Summable fun p => coef E w R p * Real.exp (-(t * omega E p)))
    (h2 : Summable fun p => coef E w R p * Real.exp (-((t + s) * omega E p)))
    (hCluster : excZ E R i₀ ≤ Real.exp (C * (L : ℝ) ^ 3 * q ^ R) - 1) :
    perGram E w R t Θ - perGram E w R (t + s) Θ ≤
      K * Real.exp (-(t * M)) +
        K * (1 + Real.exp (-(t * M))) * (Real.exp (C * (L : ℝ) ^ 3 * q ^ R) - 1) := by
  have hZΘ_pos : 0 < Zth E Θ := by linarith
  have hDF := perGram_firstDiff_le_bounded E w hw hE hE0 hM hgap hK ht hs hZΘ_pos hZ h0 h1 h2
  have hZ_split : Zth E R = 1 + excZ E R i₀ := by
    unfold Zth excZ
    have hsplit : (fun i : ι => Real.exp (-(R * E i))) =
        fun i => (if i = i₀ then Real.exp (-(R * E i)) else 0) +
          (if i = i₀ then 0 else Real.exp (-(R * E i))) := by
      funext i; by_cases hi : i = i₀ <;> simp [hi]
    have hs1 : Summable (fun i : ι => if i = i₀ then Real.exp (-(R * E i)) else 0) :=
      summable_of_ne_finset_zero (s := {i₀}) fun i hi => by
        simp only [Finset.mem_singleton] at hi; simp [hi]
    have hs2 : Summable (fun i : ι => if i = i₀ then (0 : ℝ) else Real.exp (-(R * E i))) :=
      hZ.of_nonneg_of_le (fun i => by split_ifs <;> positivity)
        (fun i => by split_ifs; exact (Real.exp_pos _).le; exact le_rfl)
    rw [hsplit, hs1.tsum_add hs2]
    have hsingle : (∑' i : ι, if i = i₀ then Real.exp (-(R * E i)) else 0) = 1 := by
      rw [tsum_ite_eq, hE0, mul_zero, neg_zero, Real.exp_zero]
    rw [hsingle]
  have hK0 : 0 ≤ K := by
    have hcol0 : 0 ≤ col w i₀ := tsum_nonneg fun j => hw j i₀
    linarith [hK i₀]
  have hexc0 : 0 ≤ excZ E R i₀ := tsum_nonneg fun i => by split_ifs <;> positivity
  have hsM_le : 1 - Real.exp (-(s * M)) ≤ 1 := by linarith [Real.exp_pos (-(s * M))]
  have hnum_le :
      K * (Real.exp (-(t * M)) * Zth E R + (1 - Real.exp (-(s * M))) * excZ E R i₀) ≤
        K * Real.exp (-(t * M)) +
          K * (1 + Real.exp (-(t * M))) * (Real.exp (C * (L : ℝ) ^ 3 * q ^ R) - 1) := by
    rw [hZ_split]
    have h1 : (1 - Real.exp (-(s * M))) * excZ E R i₀ ≤ excZ E R i₀ := by nlinarith
    have h2 : K * (Real.exp (-(t * M)) * (1 + excZ E R i₀) + (1 - Real.exp (-(s * M))) * excZ E R i₀) ≤
        K * Real.exp (-(t * M)) + K * (1 + Real.exp (-(t * M))) * excZ E R i₀ := by
      nlinarith
    have h3 : K * (1 + Real.exp (-(t * M))) * excZ E R i₀ ≤
        K * (1 + Real.exp (-(t * M))) * (Real.exp (C * (L : ℝ) ^ 3 * q ^ R) - 1) :=
      mul_le_mul_of_nonneg_left hCluster (mul_nonneg hK0 (by linarith [Real.exp_pos (-(t * M))]))
    linarith
  have hnum_nn : 0 ≤ K * (Real.exp (-(t * M)) * Zth E R + (1 - Real.exp (-(s * M))) * excZ E R i₀) := by
    have hsM_nn : 0 ≤ 1 - Real.exp (-(s * M)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    have hZ_nn : 0 ≤ Zth E R := by rw [hZ_split]; linarith
    exact mul_nonneg hK0 (add_nonneg (mul_nonneg (Real.exp_pos _).le hZ_nn) (mul_nonneg hsM_nn hexc0))
  have hdiv_le :
      K * (Real.exp (-(t * M)) * Zth E R + (1 - Real.exp (-(s * M))) * excZ E R i₀) / Zth E Θ ≤
        K * (Real.exp (-(t * M)) * Zth E R + (1 - Real.exp (-(s * M))) * excZ E R i₀) :=
    div_le_self hnum_nn hZΘ_ge
  linarith

end StrongCouplingTubeAndBoundedMark

-- ============================================================================
-- Section 4: Divergence of the Extensive-Trace × Spectral-Radius Product Bound
-- ============================================================================

section ProductBoundDivergence

/-- **Divergence of the extensive-trace × spectral-radius product bound on `R = L`:**
For any `c > 0` and `0 < q < 1`, `q^(L - 2) * exp(c * L³) → +∞` as `L → ∞`.
Shows that this specific product bound (`q^(R-2) · exp(c L³)`) diverges on the isotropic
trajectory `R = L` (does not claim that every conceivable spectral-radius route fails). -/
theorem product_bound_diverges_isotropic {c q : ℝ} (hc : 0 < c)
    (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun L : ℕ => q ^ (L - 2) * Real.exp (c * (L : ℝ) ^ 3)) atTop atTop := by
  set α : ℝ := Real.log (1 / q)
  have hα_pos : 0 < α := Real.log_pos (one_lt_one_div hq0 hq1)
  have hpow_ge : ∀ L : ℕ, 2 ≤ L →
      Real.exp (c * (L : ℝ) ^ 3 - (L : ℝ) * α) ≤ q ^ (L - 2) * Real.exp (c * (L : ℝ) ^ 3) := by
    intro L hL
    have hq_eq : q ^ (L - 2) = Real.exp (-((L - 2 : ℕ) : ℝ) * α) := by
      have hlogq : Real.log q = -α := by
        simp only [α, one_div, Real.log_inv, neg_neg]
      rw [← Real.exp_log (pow_pos hq0 (L - 2)), Real.log_pow, hlogq]
      congr 1; ring
    rw [hq_eq, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hcast : ((L - 2 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L 2
    nlinarith
  have hexp_atTop : Tendsto (fun L : ℕ => Real.exp (c * (L : ℝ) ^ 3 - (L : ℝ) * α)) atTop atTop := by
    refine Real.tendsto_exp_atTop.comp ?_
    rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((α + 1) / c)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt B
    refine ⟨max (max N₁ N₂) 1, fun L hL => ?_⟩
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast le_trans (le_max_right _ 1) hL
    have hLN1 : (N₁ : ℝ) ≤ L := by
      exact_mod_cast le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ 1)) hL
    have hLN2 : (N₂ : ℝ) ≤ L := by
      exact_mod_cast le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ 1)) hL
    have hcL : α + 1 ≤ c * (L : ℝ) := by
      have h1 : (α + 1) / c < (L : ℝ) := lt_of_lt_of_le hN₁ hLN1
      linarith [(div_lt_iff₀ hc).mp h1]
    have hcL2 : α + 1 ≤ c * (L : ℝ) ^ 2 := by nlinarith
    have hB_le : B ≤ (L : ℝ) := (lt_of_lt_of_le hN₂ hLN2).le
    nlinarith
  refine tendsto_atTop_mono' atTop ?_ hexp_atTop
  filter_upwards [eventually_ge_atTop 2] with L hL
  exact hpow_ge L hL

end ProductBoundDivergence

end

end MathIR.YM.SU2PeriodicTemporalWindingClusterTrace

#print axioms MathIR.YM.SU2PeriodicTemporalWindingClusterTrace.trivialHolonomyKernelProduct_eq_exp_action
#print axioms MathIR.YM.SU2PeriodicTemporalWindingClusterTrace.trivialHolonomyCyclicTraceIntegral_eq_kernelIntegral
#print axioms MathIR.YM.SU2PeriodicTemporalWindingClusterTrace.trivialHolonomyCyclicKernelIntegral_pos
#print axioms MathIR.YM.SU2PeriodicTemporalWindingClusterTrace.seamGaugeKernelProduct_eq_exp_action
#print axioms MathIR.YM.SU2PeriodicTemporalWindingClusterTrace.seamGaugeProjectedCyclicTraceIntegral_eq_kernelIntegral
#print axioms MathIR.YM.SU2PeriodicTemporalWindingClusterTrace.torus3D_plaq_and_edge_counts
#print axioms MathIR.YM.SU2PeriodicTemporalWindingClusterTrace.log_normalized_cyclic_integral_eq_winding_sub_tail
#print axioms MathIR.YM.SU2PeriodicTemporalWindingClusterTrace.abs_log_normalized_cyclic_integral_le
#print axioms MathIR.YM.SU2PeriodicTemporalWindingClusterTrace.tendsto_free_energy_per_slice_eq_f_inf
#print axioms MathIR.YM.SU2PeriodicTemporalWindingClusterTrace.normalized_cyclic_integral_le_exp_cube_decay
#print axioms MathIR.YM.SU2PeriodicTemporalWindingClusterTrace.isotropic_excTrace_tendsto_zero
#print axioms MathIR.YM.SU2PeriodicTemporalWindingClusterTrace.su2ProjectedTubeWeight_lt_one
#print axioms MathIR.YM.SU2PeriodicTemporalWindingClusterTrace.plaquetteMarkObs_abs_le_one
#print axioms MathIR.YM.SU2PeriodicTemporalWindingClusterTrace.plaquetteMarkObs_gaugeInvariant
#print axioms MathIR.YM.SU2PeriodicTemporalWindingClusterTrace.perGram_firstDiff_le_of_cluster_bound
#print axioms MathIR.YM.SU2PeriodicTemporalWindingClusterTrace.product_bound_diverges_isotropic
