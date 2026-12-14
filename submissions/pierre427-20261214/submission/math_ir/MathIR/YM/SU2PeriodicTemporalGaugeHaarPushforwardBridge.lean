/-
  MathIR/YM/SU2PeriodicTemporalGaugeHaarPushforwardBridge.lean
  ------------------------------------------------------------
  CONSTRUCTIVE PERIODIC TEMPORAL-GAUGE HAAR PUSHFORWARD (dispatch `seq 3491`, 2026-12-02):
  Exact Haar Pushforward from the Original 4D Periodic SU(2) Wilson All-Links Integral to the
  Seam-Gauge Cyclic Kernel Integral (`leanprover/lean4:v4.32.0`, targeted Mathlib imports only,
  zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero warnings, standard axioms
  `[propext, Classical.choice, Quot.sound]` only).

  Companion report: `proofs/reports/YM_TEMPORAL_GAUGE_HAAR_PUSHFORWARD_2026_12_02.md`.

  Proves the temporal-gauge Haar pushforward for every finite spatial slice `S : SpatialSlice`
  and temporal period `R : ℕ` with `[NeZero R]`, including `R = 1`. Taking
  `S = spatialTorus3D L` gives the 4D periodic torus with time period `R`.
  With `N_p = R * (|S.Plaq| + |S.Edge|)`, the convention
  `exp(-β * ∑_p (1 - halfReTr U_p))` multiplies the partition function here by `exp(-β * N_p)`.

  1. **Original 4D Periodic Wilson All-Links Action & Product Haar Measure (`R ≥ 1`):**
     - Spatial links `U : Fin R → SpatialConfig S` with product Haar `periodicSliceHaar S R`.
     - Temporal links `V : Fin R → GaugeGroup S` with product Haar `periodicTemporalHaar S R`.
     - Exact temporal plaquette holonomy
       `temporalPlaqHolonomy S R U V t e = U t e * V t (S.dst e) * (U (t + 1) e)⁻¹ * (V t (S.src e))⁻¹`
       (which reduces to `U t e * (U (t + 1) e)⁻¹` when `V ≡ 1`, and to
       `U 0 e * V 0 (S.dst e) * (U 0 e)⁻¹ * (V 0 (S.src e))⁻¹` at `R = 1`).
     - `full4DPeriodicWilsonAction S R U V` and `full4DPeriodicWilsonPartition S β R`.

  2. **Recursive Slice Gauge Fixing & Exact Pointwise Action Identity (`R ≥ 1`, incl. `R = 1`):**
     - `sliceGaugePrefix S R V`: recursive gauge prefix `g_0 = 1`, `g_{k+1} = g_k * V_k`.
     - `polyakovSeam S R V`: closing seam Polyakov holonomy `P(V) = V_0 * V_1 * ⋯ * V_{R-1}`
       (at `R = 1`, `polyakovSeam S 1 V = V 0`).
     - `gaugeFixedSpatial S R V U t := gaugeAct S (sliceGaugePrefix S R V t) (U t)` and
       `temporalGaugeMap S R (U, V) := (gaugeFixedSpatial S R V U, polyakovSeam S R V)`.
     - `full4DPeriodicWilsonAction_eq_seamGaugePeriodicAction`: proves pointwise exact equality
       `full4DPeriodicWilsonAction S R U V = seamGaugePeriodicAction S R (polyakovSeam S R V) (gaugeFixedSpatial S R V U)`
       using `spatialWilsonAction_gauge_invariant` and `halfReTr_conj` — matching the exact sign
       and inverse convention of `seamNextSlice` with no extra inversion.

  3. **Exact Product-Haar Pushforward (`MeasurePreserving`):**
     - `measurePreserving_gaugeFixedSpatial`: conditional on `V`, `U ↦ gaugeFixedSpatial S R V U`
       preserves `periodicSliceHaar S R` (componentwise `measurePreserving_gaugeAct`).
     - `measurePreserving_polyakovSeam`: integrating the last independent temporal link `V ⟨R-1, _⟩`
       pushes `periodicTemporalHaar S R` onto `seamGaugeHaar S` by left Haar invariance.
     - `measurePreserving_temporalGaugeMap`: proves the joint pushforward
       `MeasurePreserving (temporalGaugeMap S R) (full4DPeriodicHaar S R) ((periodicSliceHaar S R).prod (seamGaugeHaar S))`.

  4. **Exact All-Links Partition Function & Observable Pushforward Identities:**
     - `full4DPeriodic_integral_eq_seamGauge_integral`: general observable pushforward for any
       integrable function of `(gaugeFixedSpatial S R V U, polyakovSeam S R V)`.
     - `full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicTraceIntegral`:
       `full4DPeriodicWilsonPartition S β R = seamGaugeProjectedCyclicTraceIntegral S β R`.
     - `full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral`:
       `full4DPeriodicWilsonPartition S β R = seamGaugeProjectedCyclicKernelIntegral S β R`.
     - `full4DPeriodicWilsonPartition_pos`: `0 < full4DPeriodicWilsonPartition S β R`.

  classification: derived_lemma (exact temporal-gauge Haar pushforward from the 4D periodic
    SU(2) Wilson all-links integral to the seam-gauge cyclic kernel integral).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - **Operator traces:** `SU2PhysicalTransferOperatorTraceBridge` separately proves the
    trace identification for `R ≥ 2`. The downstream `SU2PhysicalTransferEigenbasisBridge` gives
    the normalized physical eigenvalue sum for `β ≥ 0` and `R ≥ 2`. The one-slice trace and
    the limit `(1/R) log Z_R → log λ₀` remain open.
  - **Periodic cluster expansion & continuum limit (open):** does NOT establish a periodic
    cluster expansion, spectral gap persistence, or the 4D continuum Yang–Mills mass gap.
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import MathIR.YM.SU2PeriodicTemporalWindingClusterTraceBridge
import MathIR.YM.PeriodicTemporalGaugeHaar

set_option maxHeartbeats 400000
noncomputable section

namespace MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward

open MeasureTheory Filter Topology
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PeriodicTemporalWindingClusterTrace

-- ============================================================================
-- Section 1: Original 4D Periodic SU(2) Wilson All-Links Action & Haar Measure
-- ============================================================================

/-- Temporal link configuration on an `R`-slice periodic lattice: at each time slice `t : Fin R`
and spatial site `x : S.Site`, `V t x : SU2Mat` is the temporal link from `(t, x)` to `(t + 1, x)`. -/
abbrev PeriodicTemporalConfig (S : SpatialSlice) (R : ℕ) := Fin R → GaugeGroup S

/-- Product Haar probability measure on all temporal links `Fin R → GaugeGroup S`. -/
def periodicTemporalHaar (S : SpatialSlice) (R : ℕ) : Measure (PeriodicTemporalConfig S R) :=
  Measure.pi (fun _ : Fin R => seamGaugeHaar S)

instance (S : SpatialSlice) (R : ℕ) : IsProbabilityMeasure (periodicTemporalHaar S R) := by
  unfold periodicTemporalHaar; infer_instance

/-- Joint product Haar probability measure on all 4D periodic links
`(Fin R → SpatialConfig S) × (Fin R → GaugeGroup S)`. -/
def full4DPeriodicHaar (S : SpatialSlice) (R : ℕ) :
    Measure ((Fin R → SpatialConfig S) × PeriodicTemporalConfig S R) :=
  (periodicSliceHaar S R).prod (periodicTemporalHaar S R)

instance (S : SpatialSlice) (R : ℕ) : IsProbabilityMeasure (full4DPeriodicHaar S R) := by
  unfold full4DPeriodicHaar; infer_instance

/-- Exact temporal plaquette holonomy on slice `t : Fin R` and spatial edge `e : S.Edge`
(oriented `(t, src e) → (t, dst e) → (t + 1, dst e) → (t + 1, src e) → (t, src e)`):
`U_t(e) * V_t(dst e) * U_{t+1}(e)⁻¹ * V_t(src e)⁻¹`.
Valid for all `R ≥ 1` (`[NeZero R]`), including `R = 1` where `t = 0` and `t + 1 = 0`. -/
def temporalPlaqHolonomy (S : SpatialSlice) (R : ℕ) [NeZero R]
    (U : Fin R → SpatialConfig S) (V : PeriodicTemporalConfig S R)
    (t : Fin R) (e : S.Edge) : SU2Mat :=
  U t e * V t (S.dst e) * (U (t + 1) e)⁻¹ * (V t (S.src e))⁻¹

/-- Sanity check: setting all temporal links to `1` recovers `U_t(e) * U_{t+1}(e)⁻¹`. -/
theorem temporalPlaqHolonomy_one (S : SpatialSlice) (R : ℕ) [NeZero R]
    (U : Fin R → SpatialConfig S) (t : Fin R) (e : S.Edge) :
    temporalPlaqHolonomy S R U (fun _ _ => (1 : SU2Mat)) t e = U t e * (U (t + 1) e)⁻¹ := by
  unfold temporalPlaqHolonomy
  simp

/-- Sanity check for `R = 1`: at `t = 0`, `t + 1 = 0` so the temporal plaquette is
`U_0(e) * V_0(dst e) * U_0(e)⁻¹ * V_0(src e)⁻¹`. -/
theorem temporalPlaqHolonomy_R1 (S : SpatialSlice)
    (U : Fin 1 → SpatialConfig S) (V : PeriodicTemporalConfig S 1) (e : S.Edge) :
    temporalPlaqHolonomy S 1 U V 0 e =
      U 0 e * V 0 (S.dst e) * (U 0 e)⁻¹ * (V 0 (S.src e))⁻¹ := by
  unfold temporalPlaqHolonomy
  rfl

/-- Full 4D periodic Wilson action on all spatial and temporal links `(U, V)`:
sum over all `t : Fin R` of the spatial plaquette action `S_sp(U_t)` plus all temporal plaquettes
`∑_e halfReTr(U_t(e) V_t(dst e) U_{t+1}(e)⁻¹ V_t(src e)⁻¹)`. -/
def full4DPeriodicWilsonAction (S : SpatialSlice) (R : ℕ) [NeZero R]
    (U : Fin R → SpatialConfig S) (V : PeriodicTemporalConfig S R) : ℝ :=
  ∑ t : Fin R, (spatialWilsonAction S (U t) +
    ∑ e : S.Edge, halfReTr (temporalPlaqHolonomy S R U V t e))

/-- Original 4D periodic Wilson partition function integrated over all spatial and temporal links
with product Haar measure `full4DPeriodicHaar S R`. -/
def full4DPeriodicWilsonPartition (S : SpatialSlice) (β : ℝ) (R : ℕ) [NeZero R] : ℝ :=
  ∫ p : (Fin R → SpatialConfig S) × PeriodicTemporalConfig S R,
    Real.exp (β * full4DPeriodicWilsonAction S R p.1 p.2) ∂(full4DPeriodicHaar S R)

-- ============================================================================
-- Section 2: Recursive Slice Gauge Fixing & Exact Pointwise Action Equality
-- ============================================================================

/-- Recursive prefix product of temporal links:
`g_0(x) = 1`, `g_{k+1}(x) = g_k(x) * V_k(x)` for `k < R`. -/
def sliceGaugePrefixAux (S : SpatialSlice) (R : ℕ) [NeZero R]
    (V : PeriodicTemporalConfig S R) : ℕ → GaugeGroup S
  | 0 => fun _ => (1 : SU2Mat)
  | k + 1 =>
    if h : k < R then
      fun x => sliceGaugePrefixAux S R V k x * V ⟨k, h⟩ x
    else
      sliceGaugePrefixAux S R V k

/-- Slice gauge transformation `g_t = V_0 * V_1 * ⋯ * V_{t-1}` for `t : Fin R`. -/
def sliceGaugePrefix (S : SpatialSlice) (R : ℕ) [NeZero R]
    (V : PeriodicTemporalConfig S R) (t : Fin R) : GaugeGroup S :=
  sliceGaugePrefixAux S R V t.val

/-- Closing seam Polyakov holonomy `P(V) = V_0 * V_1 * ⋯ * V_{R-1} : GaugeGroup S`. -/
def polyakovSeam (S : SpatialSlice) (R : ℕ) [NeZero R]
    (V : PeriodicTemporalConfig S R) : GaugeGroup S :=
  sliceGaugePrefixAux S R V R

/-- Last time index `⟨R - 1, _⟩ : Fin R`. -/
def lastTimeIdx (R : ℕ) [NeZero R] : Fin R :=
  ⟨R - 1, Nat.sub_lt (NeZero.pos R) Nat.one_pos⟩

lemma sliceGaugePrefix_zero (S : SpatialSlice) (R : ℕ) [NeZero R]
    (V : PeriodicTemporalConfig S R) :
    sliceGaugePrefix S R V 0 = fun _ => (1 : SU2Mat) := rfl

lemma sliceGaugePrefix_step (S : SpatialSlice) (R : ℕ) [NeZero R]
    (V : PeriodicTemporalConfig S R) (t : Fin R) (h : t.val + 1 < R) (x : S.Site) :
    sliceGaugePrefix S R V (t + 1) x = sliceGaugePrefix S R V t x * V t x := by
  have hval : (t + 1).val = t.val + 1 := by
    have h1lt : 1 < R := by omega
    change (t.val + (1 : Fin R).val) % R = t.val + 1
    have h1 : (1 : Fin R).val = 1 := Nat.mod_eq_of_lt h1lt
    rw [h1, Nat.mod_eq_of_lt h]
  unfold sliceGaugePrefix
  rw [hval]
  simp only [sliceGaugePrefixAux, t.isLt, ↓reduceDIte, Fin.eta]

lemma polyakovSeam_eq_last (S : SpatialSlice) (R : ℕ) [NeZero R]
    (V : PeriodicTemporalConfig S R) (t : Fin R) (ht : t.val + 1 = R) (x : S.Site) :
    polyakovSeam S R V x = sliceGaugePrefix S R V t x * V t x := by
  unfold polyakovSeam sliceGaugePrefix
  have haux : sliceGaugePrefixAux S R V R = sliceGaugePrefixAux S R V (t.val + 1) := by
    rw [ht]
  rw [haux]
  simp only [sliceGaugePrefixAux, t.isLt, ↓reduceDIte, Fin.eta]

lemma polyakovSeam_eq_lastTimeIdx (S : SpatialSlice) (R : ℕ) [NeZero R]
    (V : PeriodicTemporalConfig S R) (x : S.Site) :
    polyakovSeam S R V x = sliceGaugePrefix S R V (lastTimeIdx R) x * V (lastTimeIdx R) x := by
  apply polyakovSeam_eq_last
  change R - 1 + 1 = R
  exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne R))

/-- Sanity check for `R = 1`: `polyakovSeam S 1 V = V 0`. -/
theorem polyakovSeam_R1 (S : SpatialSlice) (V : PeriodicTemporalConfig S 1) :
    polyakovSeam S 1 V = V 0 := by
  funext x
  rw [polyakovSeam_eq_last S 1 V 0 rfl x, sliceGaugePrefix_zero, one_mul]

/-- `sliceGaugePrefixAux S R V k` depends only on `V t` for `t.val < k`. -/
lemma sliceGaugePrefixAux_congr (S : SpatialSlice) (R : ℕ) [NeZero R]
    {V V' : PeriodicTemporalConfig S R} {k : ℕ}
    (h : ∀ (t : Fin R), t.val < k → V t = V' t) :
    sliceGaugePrefixAux S R V k = sliceGaugePrefixAux S R V' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold sliceGaugePrefixAux
    split_ifs with hk
    · funext x
      have hprev := ih (fun t ht => h t (Nat.lt_succ_of_lt ht))
      have hcur : V ⟨k, hk⟩ = V' ⟨k, hk⟩ := h ⟨k, hk⟩ (Nat.lt_succ_self k)
      rw [hprev, hcur]
    · exact ih (fun t ht => h t (Nat.lt_succ_of_lt ht))

/-- In particular, `sliceGaugePrefix S R V (lastTimeIdx R)` does NOT depend on `V (lastTimeIdx R)`. -/
lemma sliceGaugePrefix_lastTimeIdx_congr (S : SpatialSlice) (R : ℕ) [NeZero R]
    {V V' : PeriodicTemporalConfig S R}
    (h : ∀ (t : Fin R), t ≠ lastTimeIdx R → V t = V' t) :
    sliceGaugePrefix S R V (lastTimeIdx R) = sliceGaugePrefix S R V' (lastTimeIdx R) := by
  apply sliceGaugePrefixAux_congr
  intro t ht
  apply h t
  intro heq
  rw [heq] at ht
  exact Nat.lt_irrefl _ ht

/-- Gauge-fixed spatial link configuration `Ũ_t = gaugeAct S g_t (U_t)`. -/
def gaugeFixedSpatial (S : SpatialSlice) (R : ℕ) [NeZero R]
    (V : PeriodicTemporalConfig S R) (U : Fin R → SpatialConfig S) : Fin R → SpatialConfig S :=
  fun t => gaugeAct S (sliceGaugePrefix S R V t) (U t)

/-- At `t = 0`, `g_0 = 1`, so `gaugeFixedSpatial S R V U 0 = U 0`. -/
lemma gaugeFixedSpatial_zero (S : SpatialSlice) (R : ℕ) [NeZero R]
    (V : PeriodicTemporalConfig S R) (U : Fin R → SpatialConfig S) :
    gaugeFixedSpatial S R V U 0 = U 0 := by
  funext e
  unfold gaugeFixedSpatial gaugeAct
  rw [sliceGaugePrefix_zero]
  simp

/-- Joint temporal-gauge pushforward map `(U, V) ↦ (Ũ(V, U), P(V))`. -/
def temporalGaugeMap (S : SpatialSlice) (R : ℕ) [NeZero R]
    (p : (Fin R → SpatialConfig S) × PeriodicTemporalConfig S R) :
    (Fin R → SpatialConfig S) × GaugeGroup S :=
  (gaugeFixedSpatial S R p.2 p.1, polyakovSeam S R p.2)

/-- Helper: on `Fin R`, `t + 1 = 0 ↔ t.val + 1 = R`. -/
private lemma fin_add_one_eq_zero_iff {R : ℕ} [NeZero R] (t : Fin R) :
    t + 1 = 0 ↔ t.val + 1 = R := by
  have hRpos : 0 < R := NeZero.pos R
  constructor
  · intro h
    by_cases hR1 : R = 1
    · subst hR1
      have : t.val = 0 := Nat.lt_one_iff.mp t.isLt
      omega
    · have h1lt : 1 < R := by omega
      have h1 : (1 : Fin R).val = 1 := Nat.mod_eq_of_lt h1lt
      have hval : (t.val + 1) % R = 0 := by
        have := congrArg Fin.val h
        simpa [Fin.val_add, h1] using this
      have hlt : t.val + 1 ≤ R := t.isLt
      rcases lt_or_eq_of_le hlt with hlt' | heq
      · rw [Nat.mod_eq_of_lt hlt'] at hval; omega
      · exact heq
  · intro h
    apply Fin.ext
    by_cases hR1 : R = 1
    · subst hR1
      exact Nat.lt_one_iff.mp (t + 1).isLt
    · have h1lt : 1 < R := by omega
      have h1 : (1 : Fin R).val = 1 := Nat.mod_eq_of_lt h1lt
      change (t.val + (1 : Fin R).val) % R = 0
      rw [h1, h, Nat.mod_self]

/-- **Exact pointwise temporal-plaquette identity (every `R ≥ 1`, including `R = 1`):**
For every slice `t : Fin R` and edge `e : S.Edge`, the gauge-fixed inter-slice product
`Ũ_t(e) * (seamNextSlice S R (P V) Ũ t e)⁻¹` is conjugate to `temporalPlaqHolonomy S R U V t e`
by `g_t(S.src e)`, so their `halfReTr` values are identically equal. -/
theorem halfReTr_temporalPlaqHolonomy_eq_seamNextSlice (S : SpatialSlice) (R : ℕ) [NeZero R]
    (U : Fin R → SpatialConfig S) (V : PeriodicTemporalConfig S R)
    (t : Fin R) (e : S.Edge) :
    halfReTr (temporalPlaqHolonomy S R U V t e) =
      halfReTr (gaugeFixedSpatial S R V U t e *
        (seamNextSlice S R (polyakovSeam S R V) (gaugeFixedSpatial S R V U) t e)⁻¹) := by
  unfold seamNextSlice
  split_ifs with hclose
  · -- Closing slice `t + 1 = 0` (including `R = 1` where `t = 0`)
    have htR : t.val + 1 = R := (fin_add_one_eq_zero_iff t).mp hclose
    have hPx : polyakovSeam S R V (S.src e) =
        sliceGaugePrefix S R V t (S.src e) * V t (S.src e) :=
      polyakovSeam_eq_last S R V t htR (S.src e)
    have hPy : polyakovSeam S R V (S.dst e) =
        sliceGaugePrefix S R V t (S.dst e) * V t (S.dst e) :=
      polyakovSeam_eq_last S R V t htR (S.dst e)
    rw [gaugeFixedSpatial_zero]
    have hconj :
        gaugeFixedSpatial S R V U t e * (gaugeAct S (polyakovSeam S R V) (U 0) e)⁻¹ =
          sliceGaugePrefix S R V t (S.src e) * temporalPlaqHolonomy S R U V t e *
            (sliceGaugePrefix S R V t (S.src e))⁻¹ := by
      unfold gaugeFixedSpatial gaugeAct temporalPlaqHolonomy
      rw [hclose, hPx, hPy]
      group
    rw [hconj, halfReTr_conj]
  · -- Interior slice `t + 1 ≠ 0`, so `t.val + 1 < R`
    have htlt : t.val + 1 < R := by
      have hle : t.val + 1 ≤ R := t.isLt
      have hne : t.val + 1 ≠ R := fun heq => hclose ((fin_add_one_eq_zero_iff t).mpr heq)
      omega
    have hgx : sliceGaugePrefix S R V (t + 1) (S.src e) =
        sliceGaugePrefix S R V t (S.src e) * V t (S.src e) :=
      sliceGaugePrefix_step S R V t htlt (S.src e)
    have hgy : sliceGaugePrefix S R V (t + 1) (S.dst e) =
        sliceGaugePrefix S R V t (S.dst e) * V t (S.dst e) :=
      sliceGaugePrefix_step S R V t htlt (S.dst e)
    have hconj :
        gaugeFixedSpatial S R V U t e * (gaugeFixedSpatial S R V U (t + 1) e)⁻¹ =
          sliceGaugePrefix S R V t (S.src e) * temporalPlaqHolonomy S R U V t e *
            (sliceGaugePrefix S R V t (S.src e))⁻¹ := by
      unfold gaugeFixedSpatial gaugeAct temporalPlaqHolonomy
      rw [hgx, hgy]
      group
    rw [hconj, halfReTr_conj]

/-- **Exact pointwise equality of the full 4D periodic Wilson action and the seam-gauge action:**
Valid for every `S : SpatialSlice`, every `R ≥ 1` (`[NeZero R]`, including `R = 1`), and all
link configurations `(U, V)`. -/
theorem full4DPeriodicWilsonAction_eq_seamGaugePeriodicAction (S : SpatialSlice) (R : ℕ) [NeZero R]
    (U : Fin R → SpatialConfig S) (V : PeriodicTemporalConfig S R) :
    full4DPeriodicWilsonAction S R U V =
      seamGaugePeriodicAction S R (polyakovSeam S R V) (gaugeFixedSpatial S R V U) := by
  unfold full4DPeriodicWilsonAction seamGaugePeriodicAction interSliceKinetic
  refine Finset.sum_congr rfl fun t _ => ?_
  have h1 : spatialWilsonAction S (U t) =
      spatialWilsonAction S (gaugeFixedSpatial S R V U t) := by
    unfold gaugeFixedSpatial
    exact (spatialWilsonAction_gauge_invariant S (sliceGaugePrefix S R V t) (U t)).symm
  have h2 : ∑ e : S.Edge, halfReTr (temporalPlaqHolonomy S R U V t e) =
      ∑ e : S.Edge, halfReTr (gaugeFixedSpatial S R V U t e *
        (seamNextSlice S R (polyakovSeam S R V) (gaugeFixedSpatial S R V U) t e)⁻¹) :=
    Finset.sum_congr rfl fun e _ =>
      halfReTr_temporalPlaqHolonomy_eq_seamNextSlice S R U V t e
  exact congrArg₂ (· + ·) h1 h2

/-- Pointwise Boltzmann weight equality with the seam-gauge cyclic transfer-kernel product. -/
theorem exp_full4DPeriodicWilsonAction_eq_seamGaugeKernelProduct (S : SpatialSlice) (β : ℝ)
    (R : ℕ) [NeZero R] (U : Fin R → SpatialConfig S) (V : PeriodicTemporalConfig S R) :
    Real.exp (β * full4DPeriodicWilsonAction S R U V) =
      ∏ t : Fin R, wilsonTransferKernel S β
        (gaugeFixedSpatial S R V U t)
        (seamNextSlice S R (polyakovSeam S R V) (gaugeFixedSpatial S R V U) t) := by
  rw [full4DPeriodicWilsonAction_eq_seamGaugePeriodicAction]
  exact (seamGaugeKernelProduct_eq_exp_action S β R (polyakovSeam S R V)
    (gaugeFixedSpatial S R V U)).symm

-- ============================================================================
-- Section 3: Exact Product-Haar Pushforward (`MeasurePreserving`)
-- ============================================================================

/-- Left multiplication on `GaugeGroup S` preserves `seamGaugeHaar S`. -/
lemma measurePreserving_seamGaugeMulLeft (S : SpatialSlice) (h : GaugeGroup S) :
    MeasurePreserving (fun g : GaugeGroup S => fun x => h x * g x)
      (seamGaugeHaar S) (seamGaugeHaar S) := by
  unfold seamGaugeHaar
  have hcomp : ∀ x : S.Site,
      MeasurePreserving (fun u : SU2Mat => h x * u) su2Haar su2Haar :=
    fun x => measurePreserving_mul_left su2Haar (h x)
  have hmeas : Measurable (fun g : GaugeGroup S => fun x => h x * g x) := by
    rw [measurable_pi_iff]
    intro x
    exact (continuous_const_mul (h x)).measurable.comp (measurable_pi_apply x)
  refine ⟨hmeas, ?_⟩
  exact (Measure.pi_map_pi (fun x => (hcomp x).measurable.aemeasurable)).trans
    (by congr 1; funext x; exact (hcomp x).map_eq)

/-- Continuity of `sliceGaugePrefixAux S R · k` in the temporal link configuration `V`. -/
lemma continuous_sliceGaugePrefixAux (S : SpatialSlice) (R : ℕ) [NeZero R] :
    ∀ k : ℕ, Continuous (fun V : PeriodicTemporalConfig S R => sliceGaugePrefixAux S R V k)
  | 0 => continuous_const
  | k + 1 => by
    unfold sliceGaugePrefixAux
    split_ifs with hk
    · rw [continuous_pi_iff]
      intro x
      exact ((continuous_apply x).comp (continuous_sliceGaugePrefixAux S R k)).mul
        ((continuous_apply x).comp (continuous_apply (⟨k, hk⟩ : Fin R)))
    · exact continuous_sliceGaugePrefixAux S R k

lemma continuous_sliceGaugePrefix (S : SpatialSlice) (R : ℕ) [NeZero R] (t : Fin R) :
    Continuous (fun V : PeriodicTemporalConfig S R => sliceGaugePrefix S R V t) :=
  continuous_sliceGaugePrefixAux S R t.val

lemma continuous_polyakovSeam (S : SpatialSlice) (R : ℕ) [NeZero R] :
    Continuous (polyakovSeam S R) :=
  continuous_sliceGaugePrefixAux S R R

lemma continuous_temporalGaugeMap (S : SpatialSlice) (R : ℕ) [NeZero R] :
    Continuous (temporalGaugeMap S R) := by
  refine Continuous.prodMk ?_ ((continuous_polyakovSeam S R).comp continuous_snd)
  rw [continuous_pi_iff]
  intro t
  rw [continuous_pi_iff]
  intro e
  unfold gaugeFixedSpatial gaugeAct
  exact (((continuous_apply (S.src e)).comp
      ((continuous_sliceGaugePrefix S R t).comp continuous_snd)).mul
    ((continuous_apply e).comp ((continuous_apply t).comp continuous_fst))).mul
    (((continuous_apply (S.dst e)).comp
      ((continuous_sliceGaugePrefix S R t).comp continuous_snd)).inv)

/-- **Step 3A (Conditional spatial Haar preservation):**
For every fixed temporal link configuration `V`, the slice-by-slice gauge transformation
`U ↦ gaugeFixedSpatial S R V U` preserves `periodicSliceHaar S R`. -/
theorem measurePreserving_gaugeFixedSpatial (S : SpatialSlice) (R : ℕ) [NeZero R]
    (V : PeriodicTemporalConfig S R) :
    MeasurePreserving (gaugeFixedSpatial S R V) (periodicSliceHaar S R) (periodicSliceHaar S R) := by
  unfold periodicSliceHaar gaugeFixedSpatial
  have hcomp : ∀ t : Fin R,
      MeasurePreserving (gaugeAct S (sliceGaugePrefix S R V t)) (sliceHaar S) (sliceHaar S) :=
    fun t => measurePreserving_gaugeAct S (sliceGaugePrefix S R V t)
  have hmeas : Measurable (fun U : Fin R → SpatialConfig S =>
      fun t : Fin R => gaugeAct S (sliceGaugePrefix S R V t) (U t)) := by
    rw [measurable_pi_iff]
    intro t
    exact (hcomp t).measurable.comp (measurable_pi_apply t)
  refine ⟨hmeas, ?_⟩
  exact (Measure.pi_map_pi (fun t => (hcomp t).measurable.aemeasurable)).trans
    (by congr 1; funext t; exact (hcomp t).map_eq)

/-- Prefix products agree with the generic increasing-time ordered product. -/
theorem sliceGaugePrefixAux_eq_orderedProduct (S : SpatialSlice) (R : ℕ) [NeZero R]
    (V : PeriodicTemporalConfig S R) :
    ∀ k (hk : k ≤ R), sliceGaugePrefixAux S R V k =
      MathIR.YM.PeriodicTemporalGaugeHaar.orderedProduct k
        (fun t => V ⟨t, lt_of_lt_of_le t.2 hk⟩)
  | 0, _ => rfl
  | k + 1, hk => by
    have h : k < R := hk
    simp only [sliceGaugePrefixAux, dif_pos h, MathIR.YM.PeriodicTemporalGaugeHaar.orderedProduct]
    rw [sliceGaugePrefixAux_eq_orderedProduct S R V k h.le]
    rfl

/-- **Step 3B (Seam Polyakov Haar preservation):**
Integrating the last independent temporal link `V ⟨R - 1, _⟩` pushes `periodicTemporalHaar S R`
onto `seamGaugeHaar S` under `polyakovSeam S R`, for every `R ≥ 1` (including `R = 1`). -/
theorem measurePreserving_polyakovSeam (S : SpatialSlice) (R : ℕ) [NeZero R] :
    MeasurePreserving (polyakovSeam S R) (periodicTemporalHaar S R) (seamGaugeHaar S) := by
  obtain ⟨n, rfl⟩ : ∃ n, R = n + 1 := ⟨R - 1, (Nat.succ_pred_eq_of_pos (NeZero.pos R)).symm⟩
  haveI : (seamGaugeHaar S).IsMulLeftInvariant :=
    ⟨fun g => (measurePreserving_seamGaugeMulLeft S g).map_eq⟩
  have he : polyakovSeam S (n + 1) =
      MathIR.YM.PeriodicTemporalGaugeHaar.orderedProduct (n + 1) := by
    funext V
    exact sliceGaugePrefixAux_eq_orderedProduct S (n + 1) V (n + 1) le_rfl
  rw [he]
  exact MathIR.YM.PeriodicTemporalGaugeHaar.measurePreserving_orderedProduct
    (G := GaugeGroup S) (seamGaugeHaar S) n

/-- **Step 3C (Joint temporal-gauge map Haar preservation):**
The temporal-gauge pushforward `(U, V) ↦ (gaugeFixedSpatial S R V U, polyakovSeam S R V)`
pushes `full4DPeriodicHaar S R` exactly onto `(periodicSliceHaar S R).prod (seamGaugeHaar S)`,
for every `S : SpatialSlice` and every `R ≥ 1` (including `R = 1`). -/
theorem measurePreserving_temporalGaugeMap (S : SpatialSlice) (R : ℕ) [NeZero R] :
    MeasurePreserving (temporalGaugeMap S R)
      (full4DPeriodicHaar S R)
      ((periodicSliceHaar S R).prod (seamGaugeHaar S)) := by
  have hf : Measurable (Function.uncurry (gaugeFixedSpatial S R)) :=
    ((continuous_fst.comp (continuous_temporalGaugeMap S R)).comp continuous_swap).measurable
  exact MathIR.YM.PeriodicTemporalGaugeHaar.measurePreserving_fix
    (periodicSliceHaar S R) (periodicTemporalHaar S R) (seamGaugeHaar S)
    (measurePreserving_polyakovSeam S R) hf (measurePreserving_gaugeFixedSpatial S R)

-- ============================================================================
-- Section 4: Exact All-Links Partition Function & Observable Pushforward
-- ============================================================================

/-- **General observable pushforward:** for any integrable function `F` of the gauge-fixed
spatial slices and seam Polyakov loop, its expectation under `full4DPeriodicHaar S R` equals
its iterated integral over `periodicSliceHaar S R` and `seamGaugeHaar S`. -/
theorem full4DPeriodic_integral_eq_seamGauge_integral (S : SpatialSlice) (R : ℕ) [NeZero R]
    (F : (Fin R → SpatialConfig S) × GaugeGroup S → ℝ)
    (hF : Integrable F ((periodicSliceHaar S R).prod (seamGaugeHaar S))) :
    ∫ p : (Fin R → SpatialConfig S) × PeriodicTemporalConfig S R,
      F (temporalGaugeMap S R p) ∂(full4DPeriodicHaar S R) =
    ∫ g : GaugeGroup S,
      (∫ U : Fin R → SpatialConfig S, F (U, g) ∂(periodicSliceHaar S R))
      ∂(seamGaugeHaar S) := by
  have hcomp : ∫ p : (Fin R → SpatialConfig S) × PeriodicTemporalConfig S R,
      F (temporalGaugeMap S R p) ∂(full4DPeriodicHaar S R) =
      ∫ q : (Fin R → SpatialConfig S) × GaugeGroup S,
        F q ∂((periodicSliceHaar S R).prod (seamGaugeHaar S)) := by
    rw [← (measurePreserving_temporalGaugeMap S R).map_eq]
    exact (integral_map (continuous_temporalGaugeMap S R).measurable.aemeasurable
      (by
        rw [(measurePreserving_temporalGaugeMap S R).map_eq]
        exact hF.aestronglyMeasurable)).symm
  rw [hcomp]
  exact integral_prod_symm F hF

/-- Measurability of `seamNextSlice S R q.2 q.1 t` on `(Fin R → SpatialConfig S) × GaugeGroup S`. -/
lemma measurable_seamNextSlice_pair (S : SpatialSlice) (R : ℕ) [NeZero R] (t : Fin R) :
    Measurable (fun q : (Fin R → SpatialConfig S) × GaugeGroup S =>
      seamNextSlice S R q.2 q.1 t) := by
  unfold seamNextSlice
  split_ifs with hclose
  · rw [measurable_pi_iff]
    intro e
    unfold gaugeAct
    exact (((measurable_pi_apply (S.src e)).comp measurable_snd).mul
      ((measurable_pi_apply e).comp ((measurable_pi_apply (0 : Fin R)).comp measurable_fst))).mul
      (((measurable_pi_apply (S.dst e)).comp measurable_snd).inv)
  · exact (measurable_pi_apply (t + 1)).comp measurable_fst

/-- Measurability of `exp (β * seamGaugePeriodicAction S R q.2 q.1)` via the exact kernel
product identity and `measurable_wilsonTransferKernel_comp`. -/
lemma measurable_exp_seamGaugePeriodicAction_pair (S : SpatialSlice) (β : ℝ) (R : ℕ) [NeZero R] :
    Measurable (fun q : (Fin R → SpatialConfig S) × GaugeGroup S =>
      Real.exp (β * seamGaugePeriodicAction S R q.2 q.1)) := by
  have heq : (fun q : (Fin R → SpatialConfig S) × GaugeGroup S =>
      Real.exp (β * seamGaugePeriodicAction S R q.2 q.1)) =
      fun q => ∏ t : Fin R, wilsonTransferKernel S β (q.1 t) (seamNextSlice S R q.2 q.1 t) := by
    funext q
    exact (seamGaugeKernelProduct_eq_exp_action S β R q.2 q.1).symm
  rw [heq]
  have haux : ∀ s : Finset (Fin R),
      Measurable (fun q : (Fin R → SpatialConfig S) × GaugeGroup S =>
        ∏ t ∈ s, wilsonTransferKernel S β (q.1 t) (seamNextSlice S R q.2 q.1 t)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact measurable_const
    | @insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (measurable_wilsonTransferKernel_comp S β
        ((measurable_pi_apply a).comp measurable_fst)
        (measurable_seamNextSlice_pair S R a)).mul ih
  exact haux Finset.univ

/-- Integrability of `exp (β * seamGaugePeriodicAction S R g U)` on the product Haar space. -/
lemma integrable_exp_seamGaugePeriodicAction (S : SpatialSlice) (β : ℝ) (R : ℕ) [NeZero R] :
    Integrable
      (fun q : (Fin R → SpatialConfig S) × GaugeGroup S =>
        Real.exp (β * seamGaugePeriodicAction S R q.2 q.1))
      ((periodicSliceHaar S R).prod (seamGaugeHaar S)) := by
  refine Integrable.of_bound
    (measurable_exp_seamGaugePeriodicAction_pair S β R).aestronglyMeasurable
    ((kernelCMax S |β|) ^ R)
    (Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [← seamGaugeKernelProduct_eq_exp_action S β R q.2 q.1]
  calc ∏ t : Fin R, wilsonTransferKernel S β (q.1 t) (seamNextSlice S R q.2 q.1 t)
      ≤ ∏ _t : Fin R, kernelCMax S |β| :=
        Finset.prod_le_prod
          (fun t _ => le_of_lt (wilsonTransferKernel_pos S β (q.1 t) (seamNextSlice S R q.2 q.1 t)))
          (fun t _ => (wilsonTransferKernel_bounds_abs S β (q.1 t) (seamNextSlice S R q.2 q.1 t)).2)
    _ = (kernelCMax S |β|) ^ R := by simp

/-- **MAIN THEOREM 1 (All-links 4D periodic Wilson partition function = seam-gauge cyclic
exponential integral):**
Valid for every finite spatial slice `S`, every coupling `β : ℝ`, and every `R ≥ 1`
(including `R = 1`). -/
theorem full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral
    (S : SpatialSlice) (β : ℝ) (R : ℕ) [NeZero R] :
    full4DPeriodicWilsonPartition S β R =
      seamGaugeProjectedCyclicKernelIntegral S β R := by
  unfold full4DPeriodicWilsonPartition seamGaugeProjectedCyclicKernelIntegral
  have hrew : ∀ p : (Fin R → SpatialConfig S) × PeriodicTemporalConfig S R,
      Real.exp (β * full4DPeriodicWilsonAction S R p.1 p.2) =
        Real.exp (β * seamGaugePeriodicAction S R (temporalGaugeMap S R p).2
          (temporalGaugeMap S R p).1) := by
    intro p
    rw [full4DPeriodicWilsonAction_eq_seamGaugePeriodicAction]
    rfl
  simp_rw [hrew]
  exact full4DPeriodic_integral_eq_seamGauge_integral S R
    (fun q => Real.exp (β * seamGaugePeriodicAction S R q.2 q.1))
    (integrable_exp_seamGaugePeriodicAction S β R)

/-- **MAIN THEOREM 2 (All-links 4D periodic Wilson partition function = seam-gauge cyclic
transfer-kernel integral):**
Composes Theorem 1 with `seamGaugeProjectedCyclicTraceIntegral_eq_kernelIntegral`. -/
theorem full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicTraceIntegral
    (S : SpatialSlice) (β : ℝ) (R : ℕ) [NeZero R] :
    full4DPeriodicWilsonPartition S β R =
      seamGaugeProjectedCyclicTraceIntegral S β R := by
  rw [full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral,
    seamGaugeProjectedCyclicTraceIntegral_eq_kernelIntegral]

/-- Strict positivity of the original 4D periodic Wilson partition function for all `S, β, R ≥ 1`. -/
theorem full4DPeriodicWilsonPartition_pos (S : SpatialSlice) (β : ℝ) (R : ℕ) [NeZero R] :
    0 < full4DPeriodicWilsonPartition S β R := by
  rw [full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral]
  unfold seamGaugeProjectedCyclicKernelIntegral
  rw [← integral_prod_symm (fun q : (Fin R → SpatialConfig S) × GaugeGroup S =>
      Real.exp (β * seamGaugePeriodicAction S R q.2 q.1))
    (integrable_exp_seamGaugePeriodicAction S β R)]
  have hge : (kernelCMin S |β|) ^ R ≤
      ∫ q : (Fin R → SpatialConfig S) × GaugeGroup S,
        Real.exp (β * seamGaugePeriodicAction S R q.2 q.1)
        ∂((periodicSliceHaar S R).prod (seamGaugeHaar S)) := by
    calc (kernelCMin S |β|) ^ R
        = ∫ _q : (Fin R → SpatialConfig S) × GaugeGroup S, (kernelCMin S |β|) ^ R
            ∂((periodicSliceHaar S R).prod (seamGaugeHaar S)) := by
          rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ q : (Fin R → SpatialConfig S) × GaugeGroup S,
            Real.exp (β * seamGaugePeriodicAction S R q.2 q.1)
            ∂((periodicSliceHaar S R).prod (seamGaugeHaar S)) := by
          refine integral_mono (integrable_const _)
            (integrable_exp_seamGaugePeriodicAction S β R) fun q => ?_
          rw [← seamGaugeKernelProduct_eq_exp_action S β R q.2 q.1]
          calc (kernelCMin S |β|) ^ R
              = ∏ _t : Fin R, kernelCMin S |β| := by simp
            _ ≤ ∏ t : Fin R, wilsonTransferKernel S β (q.1 t) (seamNextSlice S R q.2 q.1 t) :=
                Finset.prod_le_prod
                  (fun _ _ => le_of_lt (kernelCMin_pos S |β|))
                  (fun t _ => (wilsonTransferKernel_bounds_abs S β (q.1 t)
                    (seamNextSlice S R q.2 q.1 t)).1)
  exact lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) R) hge

end MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward

#print axioms MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward.temporalPlaqHolonomy_one
#print axioms MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward.temporalPlaqHolonomy_R1
#print axioms MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward.polyakovSeam_R1
#print axioms MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward.halfReTr_temporalPlaqHolonomy_eq_seamNextSlice
#print axioms MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward.full4DPeriodicWilsonAction_eq_seamGaugePeriodicAction
#print axioms MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward.exp_full4DPeriodicWilsonAction_eq_seamGaugeKernelProduct
#print axioms MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward.measurePreserving_gaugeFixedSpatial
#print axioms MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward.measurePreserving_polyakovSeam
#print axioms MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward.measurePreserving_temporalGaugeMap
#print axioms MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward.full4DPeriodic_integral_eq_seamGauge_integral
#print axioms MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward.full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral
#print axioms MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward.full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicTraceIntegral
#print axioms MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward.full4DPeriodicWilsonPartition_pos
