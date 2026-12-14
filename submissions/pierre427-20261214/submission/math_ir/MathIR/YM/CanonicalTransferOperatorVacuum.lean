/-
  MathIR/YM/CanonicalTransferOperatorVacuum.lean
  ----------------------------------------------
  Canonical Physical Temporal-Gauge `SU(2)` Transfer Operator, Exact Path-Integral
  Correlator Identification (Open & Periodic Time), Spatial Gauge-Invariant Projection,
  Correct Principal-Eigenpair `(r_0, ψ_0)` Vacuum Normalization & Doob `h`-Transform,
  Unconditional Finite-Volume Doeblin Gap, and Spectral-Measure Support Theorem
  (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorry`, zero custom axioms).

  Addresses Constructive Yang–Mills Priority C / Deliverable 3 (Section 4:
  Physical transfer operator and correct vacuum):
    - Audits and resolves the structural limitations of
      `PhysicalWilsonTransferOperatorBridge.lean` (which assumed arbitrary slice measure `μ`,
      scalar normalization `1 / Z_slice`, `hVac : T_norm 1 = 1`, and `hGap`) and
      `SU2PhysicalTransferOperator.lean` (which lacked the `SU2Mat` / `su2Haar` instantiation,
      spatial gauge projector `P_phys`, periodic-boundary trace correlators, `(r_0, ψ_0)`
      Doob `h`-transform, Doeblin finite-volume gap, and spectral-measure support theorem).

  What IS formally proved in this module (Lean 4.32.0 + Mathlib, zero `sorryAx`,
  zero custom axioms, standard axioms `propext`, `Classical.choice`, `Quot.sound` only):
    1. **Physical Spatial-Slice Instantiation (`SU2Mat`, `su2Haar`, `halfReTr`):**
       - Abstract finite oriented spatial slice `SpatialSlice` and concrete 3D spatial torus
         `spatialTorus3D L` (`(Fin L)^3` sites, `3 L^3` spatial edges, `3 L^3` closed plaquettes).
       - Link configuration space `SpatialConfig S := S.Edge → SU2Mat` equipped with canonical
         product Haar probability measure `sliceHaar S := Measure.pi (fun _ => su2Haar)`.
       - Exact spatial Wilson action `spatialWilsonAction S U = ∑ p, halfReTr (plaqHolonomy S U p)`
         and exact temporal-gauge inter-slice Wilson kernel
           `K(U, U') = exp((β/2) S_spatial(U)) * exp(β ∑_e halfReTr(U_e (U'_e)⁻¹)) * exp((β/2) S_spatial(U'))`.
       - Proved: symmetry (`wilsonTransferKernel_symm`), continuity (`continuous_wilsonTransferKernel`),
         strict positivity (`wilsonTransferKernel_pos`), explicit two-sided bounds
         `c_min S β ≤ K(U, U') ≤ c_max S β` (`wilsonTransferKernel_bounds`), and Hilbert–Schmidt
         finiteness `∫∫ K² ≤ c_max²` (`wilsonTransferKernel_hilbertSchmidt`).
       - Spatial gauge group `GaugeGroup S := S.Site → SU2Mat` with product Haar probability
         measure `gaugeHaar S`, Haar-measure preservation (`measurePreserving_gaugeAct`),
         exact kernel invariance (`wilsonTransferKernel_gauge_invariant`), and spatial
         gauge-invariant projection `(gaugeProj S f) U = ∫ g, f (g · U) ∂gaugeHaar S`
         proved gauge-invariant, idempotent, self-adjoint on `L²(sliceHaar S)`, and commuting
         with the transfer operator `T` (`transferOp_comm_gaugeProj`).
    2. **Exact Path-Integral Correlator Identification (Open & Periodic Time):**
       - Open time boundaries (`0 .. N`): general `(N + 1)`-slice path-integral identity
         (`openPathIntegral_eq_iter_transferOp`): the multi-insertion path integral equals
         `∫ (M_{F_0} T M_{F_1} ... T M_{F_N} 1) dμ_slice` (`iterObsPropagate`), plus the
         two-point open boundary correlator `⟨φ_L, T^N φ_R⟩ = ∫ ... dμ_path`
         (`openBoundaryTwoPoint_eq_pathIntegral`).
       - Periodic time (`N ≥ 1` slices): exact iterated kernel `iterKernel S β n`,
         `(T^n f) U = ∫ V, iterKernel S β n U V * f V ∂μ` (`transferOp_pow_eq_iterKernel`),
         exact periodic partition function trace identity
         `Z_periodic S β N = ∫ U, iterKernel S β N U U ∂μ > 0` (`Z_periodic_eq_kernelTrace`),
         and exact periodic two-point correlator identity
         `periodicTwoPoint S β N t F G = Tr(M_F T^t M_G T^{N-t}) / Tr(T^N)`
         (`periodicTwoPoint_eq_kernelTrace`).
    3. **Correct Vacuum Normalization (`r_0`, `ψ_0`, NOT `Z_slice`) & Doob `h`-Transform:**
       - Explicit non-constancy witness (`transferOp_one_not_const`): on the 1-plaquette
         spatial slice `unitSquareSlice`, for EVERY `β > 0`, `(T 1)(1) > (T 1)(squareFlipConfig)`, hence
         `∀ c : ℝ, T 1 ≠ c • 1` (in particular `T 1 ≠ 1` and `(1 / Z_slice) • T 1 ≠ 1`).
       - Explicit `PrincipalEigenpair S β` structure packaging a strictly positive bounded
         measurable principal eigenfunction `ψ_0 > 0` (`T ψ_0 = r_0 • ψ_0`, `r_0 > 0`,
         `∫ ψ_0² dμ = 1`). Krein–Rutman / Jentzsch existence of `(r_0, ψ_0)` for strictly
         positive continuous symmetric Hilbert–Schmidt kernels on compact spaces is explicitly
         kept as a structured spectral input (never hidden).
       - Ground-state probability measure `dν_0 = ψ_0² dμ_slice` (`groundStateMeasure`),
         normalized transfer operator `T_norm = r_0⁻¹ • T` (`transferOpNorm`), and Doob
         `h`-transformed Markov operator `P f = (r_0 * ψ_0)⁻¹ * T (ψ_0 * f)` (`doobMarkovOp`).
       - Proved: (1) `P 1 = 1` (`doobMarkovOp_one`), (2) `f ≥ 0 → P f ≥ 0`
         (`doobMarkovOp_nonneg`), (3) reversibility / self-adjointness wrt `ν_0`
         (`doobMarkovOp_selfAdjoint`), (4) exact unitary equivalence `U_doob : f ↦ ψ_0 * f`
         between `L²(ν_0)` and `L²(μ_slice)` intertwining `P` and `T_norm`, establishing exact
         equivalence of the excited-sector norm `‖T_norm|_{ψ_0^⊥}‖` and the Markov spectral
         gap `‖P|_{1^⊥}‖` (`excited_sector_norm_equiv_doob`), plus `‖T_norm‖_{L²} ≤ 1`.
    4. **Unconditional Finite-Volume Positivity-Improvement / Doeblin Gap:**
       - Proved directly from `c_min ≤ K(U, U') ≤ c_max`: the Doob kernel satisfies
         `K_P(U, U') ≥ (c_min / c_max)²` everywhere (`doobKernel_ge_ratio_sq`), yielding the
         unconditional finite-volume contraction
           `‖P|_{1^⊥}‖ ≤ 1 - (c_min / c_max)² < 1` (`doobMarkovOp_finite_volume_doeblin_gap`)
         and equivalently
           `‖T_norm|_{ψ_0^⊥}‖ ≤ 1 - (c_min / c_max)² < 1` (`transferOpNorm_finite_volume_doeblin_gap`).
       - Explicitly noted: `c_min / c_max = exp(-2 * β * (|P| + |E|))` degrades exponentially
         in spatial slice volume `|P| + |E|` and is NOT a uniform-in-volume spectral gap.
    5. **Spectral-Measure Support Theorem (NO `hClust` or `hGap`):**
       - For any finite positive Borel measure `ν` on `ℝ` supported on `[0, M]` (`0 ≤ M`),
         if `∃ C ≥ 0, ∀ n : ℕ, ∫ λ in [0, M], λ^n ∂ν ≤ C * ρ^n` (`0 ≤ ρ`), then
         `ν ((ρ, M]) = 0` (`spectralMeasure_null_above_of_moment_decay`). Notice `C = C_ψ`
         may depend arbitrarily on `ψ` (no uniform prefactor required).
       - Consequently, for any bounded self-adjoint operator `T` on a real Hilbert space `H`,
         per-vector moment decay `⟪ψ, T^n ψ⟫ ≤ C_ψ * ρ^n` on a dense physical observable
         class `D ⊆ H` implies `‖T ψ‖ ≤ ρ * ‖ψ‖` on ALL of `H`
         (`dense_decay_implies_global_contraction`), and coercivity / spectral exclusion
         `(μ - ρ) * ‖ψ‖ ≤ ‖(μ • 1 - T) ψ‖` for all `μ > ρ` (`resolvent_lower_bound_above_rho`),
         establishing `spec(T|_{ψ_0^⊥}) ⊆ [0, ρ]` directly from Euclidean temporal covariance decay.

  `what_it_does_not_establish`:
    - Does NOT prove Krein–Rutman / Jentzsch existence of the principal eigenpair `(r_0, ψ_0)`
      from scratch in Mathlib (it is explicitly packaged in `PrincipalEigenpair`).
    - Does NOT prove a uniform-in-volume spectral gap `ρ < 1` independent of `|P| + |E|`
      for 4D `SU(2)` Wilson lattice gauge theory (the proved Doeblin gap degrades as
      `exp(-4 * β * (|P| + |E|))`).
    - Does NOT construct the spectral theorem (existence of `ν_ψ` from a general bounded
      self-adjoint operator `T` on `H`); `dense_decay_implies_global_contraction` takes the
      spectral-measure representation on the dense observable class as an explicit input.
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2HaarWeylPushforwardBridge
import MathIR.YM.PhysicalWilsonTransferOperatorBridge

set_option maxHeartbeats 600000

open scoped BigOperators RealInnerProductSpace ENNReal
open MeasureTheory Filter Topology Set
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator

namespace MathIR.YM.CanonicalTransferOperatorVacuum

noncomputable section

-- ============================================================================
-- Section 0: Elementary `SU2Mat` & `su2Haar` Helpers
-- ============================================================================

/-- `halfReTr` is invariant under group inversion in `SU2Mat`:
    `halfReTr (U⁻¹) = halfReTr U`. -/
theorem halfReTr_inv (U : SU2Mat) : halfReTr (U⁻¹) = halfReTr U := by
  unfold halfReTr
  have htr : Matrix.trace (U⁻¹).val = star (Matrix.trace U.val) := by
    change Matrix.trace (star U.val) = star (Matrix.trace U.val)
    simp [Matrix.trace, Matrix.diag_apply, Matrix.star_apply, Fin.sum_univ_two]
  rw [htr, Complex.star_def, Complex.conj_re]

/-- Central element `-I ∈ SU(2)`. -/
def su2NegOne : SU2Mat where
  val := -(1 : Matrix (Fin 2) (Fin 2) ℂ)
  unitary_right := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  unitary_left := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  det_eq_one := by
    simp [Matrix.det_fin_two]

lemma su2NegOne_mul_comm (U : SU2Mat) : su2NegOne * U = U * su2NegOne := by
  apply SU2Mat.ext
  change -(1 : Matrix (Fin 2) (Fin 2) ℂ) * U.val = U.val * -(1 : Matrix (Fin 2) (Fin 2) ℂ)
  simp

lemma su2NegOne_inv : su2NegOne⁻¹ = su2NegOne := by
  apply SU2Mat.ext
  change star (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) = -(1 : Matrix (Fin 2) (Fin 2) ℂ)
  ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.star_apply]

lemma halfReTr_su2NegOne_mul (U : SU2Mat) : halfReTr (su2NegOne * U) = -halfReTr U := by
  unfold halfReTr
  have htr : Matrix.trace (su2NegOne * U).val = -Matrix.trace U.val := by
    change Matrix.trace (-(1 : Matrix (Fin 2) (Fin 2) ℂ) * U.val) = -Matrix.trace U.val
    simp [Matrix.trace_neg]
  rw [htr, Complex.neg_re]
  ring

lemma halfReTr_one : halfReTr (1 : SU2Mat) = 1 := by
  unfold halfReTr
  have htr : Matrix.trace (1 : SU2Mat).val = (2 : ℂ) := by
    change Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ) = 2
    simp [Matrix.trace]
  rw [htr]
  norm_num

/-- `su2Haar` assigns strictly positive measure to every nonempty open set in `SU2Mat`. -/
instance isOpenPosMeasure_su2Haar : Measure.IsOpenPosMeasure su2Haar := by
  constructor
  intro U hU hne
  rcases hne with ⟨u₀, hu₀⟩
  have hcover : (Set.univ : Set SU2Mat) ⊆ ⋃ g : SU2Mat, (fun y => g * y) ⁻¹' U := by
    intro x _
    refine Set.mem_iUnion.mpr ⟨u₀ * x⁻¹, ?_⟩
    simpa [mul_assoc] using hu₀
  have hopen : ∀ g : SU2Mat, IsOpen ((fun y : SU2Mat => g * y) ⁻¹' U) :=
    fun g => hU.preimage (continuous_const_mul g)
  rcases isCompact_univ.elim_finite_subcover _ hopen hcover with ⟨s, hs⟩
  intro hU0
  have huniv0 : su2Haar (Set.univ : Set SU2Mat) = 0 := by
    refine le_antisymm ?_ bot_le
    calc
      su2Haar (Set.univ : Set SU2Mat)
          ≤ su2Haar (⋃ g ∈ s, (fun y : SU2Mat => g * y) ⁻¹' U) := measure_mono hs
      _ ≤ ∑ g ∈ s, su2Haar ((fun y : SU2Mat => g * y) ⁻¹' U) := measure_biUnion_finset_le s _
      _ = ∑ g ∈ s, su2Haar U := by
            refine Finset.sum_congr rfl fun g _ => ?_
            exact measure_preimage_mul su2Haar g U
      _ = 0 := by simp [hU0]
  have h1 : su2Haar (Set.univ : Set SU2Mat) = 1 := measure_univ
  rw [h1] at huniv0
  exact one_ne_zero huniv0

/-- Product Haar measure `Measure.pi (fun _ : ι => su2Haar)` is `IsOpenPosMeasure` on any
    finite index type `ι`. -/
instance isOpenPosMeasure_pi_su2Haar {ι : Type*} [Fintype ι] :
    Measure.IsOpenPosMeasure (Measure.pi (fun _ : ι => su2Haar)) := by
  classical
  constructor
  intro U hU ⟨x, hx⟩
  rw [isOpen_pi_iff] at hU
  rcases hU x hx with ⟨I, u, hu_open, hsub⟩
  have hbox_pos : 0 < Measure.pi (fun _ : ι => su2Haar) (Set.univ.pi fun i => if i ∈ I then u i else Set.univ) := by
    rw [Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    by_cases hi : i ∈ I
    · simp only [hi, ↓reduceIte]
      exact ne_of_gt ((hu_open i hi).1.measure_pos su2Haar ⟨x i, (hu_open i hi).2⟩)
    · simp [hi]
  have hbox_sub : (Set.univ.pi fun i => if i ∈ I then u i else Set.univ) ⊆ U := by
    intro y hy
    refine hsub ?_
    intro i hi
    have h := hy i (Set.mem_univ i)
    dsimp only at h
    rwa [if_pos (Finset.mem_coe.mp hi)] at h
  exact ne_of_gt (lt_of_lt_of_le hbox_pos (measure_mono hbox_sub))

-- ============================================================================
-- Section 1: Physical Spatial-Slice Instantiation (`SU2Mat`, `su2Haar`, `halfReTr`)
-- ============================================================================

/-- An oriented finite spatial lattice slice `(Site, Edge, Plaq)` with closed 4-edge
    plaquette boundaries. Each plaquette `p` has 4 edges `e0, e1, e2, e3` oriented so
    that `e0` goes `v0 → v1`, `e1` goes `v1 → v2`, `e2` goes `v3 → v2` (traversed in reverse),
    and `e3` goes `v0 → v3` (traversed in reverse), ensuring exact gauge invariance of
    the plaquette holonomy `U_{e0} U_{e1} U_{e2}⁻¹ U_{e3}⁻¹`. -/
structure SpatialSlice where
  Site : Type
  Edge : Type
  Plaq : Type
  [finSite : Fintype Site]
  [finEdge : Fintype Edge]
  [finPlaq : Fintype Plaq]
  [decSite : DecidableEq Site]
  [decEdge : DecidableEq Edge]
  [decPlaq : DecidableEq Plaq]
  src : Edge → Site
  dst : Edge → Site
  p0 : Plaq → Edge
  p1 : Plaq → Edge
  p2 : Plaq → Edge
  p3 : Plaq → Edge
  loop01 : ∀ p, dst (p0 p) = src (p1 p)
  loop12 : ∀ p, dst (p1 p) = dst (p2 p)
  loop23 : ∀ p, src (p2 p) = dst (p3 p)
  loop30 : ∀ p, src (p3 p) = src (p0 p)

attribute [instance] SpatialSlice.finSite SpatialSlice.finEdge SpatialSlice.finPlaq
attribute [instance] SpatialSlice.decSite SpatialSlice.decEdge SpatialSlice.decPlaq

/-- Concrete 3D spatial torus `T³_L = (ℤ / Lℤ)³` with `L³` sites, `3 L³` spatial edges,
    and `3 L³` oriented spatial plaquettes (`xy`, `yz`, `zx` planes). -/
def spatialTorus3D (L : ℕ) [NeZero L] : SpatialSlice where
  Site := Fin L × Fin L × Fin L
  Edge := (Fin L × Fin L × Fin L) × Fin 3
  Plaq := (Fin L × Fin L × Fin L) × Fin 3
  src e := e.1
  dst e :=
    match e.2 with
    | ⟨0, _⟩ => (e.1.1 + 1, e.1.2.1, e.1.2.2)
    | ⟨1, _⟩ => (e.1.1, e.1.2.1 + 1, e.1.2.2)
    | ⟨2, _⟩ => (e.1.1, e.1.2.1, e.1.2.2 + 1)
  p0 p :=
    match p.2 with
    | ⟨0, _⟩ => (p.1, ⟨0, by omega⟩)
    | ⟨1, _⟩ => (p.1, ⟨1, by omega⟩)
    | ⟨2, _⟩ => (p.1, ⟨2, by omega⟩)
  p1 p :=
    match p.2 with
    | ⟨0, _⟩ => ((p.1.1 + 1, p.1.2.1, p.1.2.2), ⟨1, by omega⟩)
    | ⟨1, _⟩ => ((p.1.1, p.1.2.1 + 1, p.1.2.2), ⟨2, by omega⟩)
    | ⟨2, _⟩ => ((p.1.1, p.1.2.1, p.1.2.2 + 1), ⟨0, by omega⟩)
  p2 p :=
    match p.2 with
    | ⟨0, _⟩ => ((p.1.1, p.1.2.1 + 1, p.1.2.2), ⟨0, by omega⟩)
    | ⟨1, _⟩ => ((p.1.1, p.1.2.1, p.1.2.2 + 1), ⟨1, by omega⟩)
    | ⟨2, _⟩ => ((p.1.1 + 1, p.1.2.1, p.1.2.2), ⟨2, by omega⟩)
  p3 p :=
    match p.2 with
    | ⟨0, _⟩ => (p.1, ⟨1, by omega⟩)
    | ⟨1, _⟩ => (p.1, ⟨2, by omega⟩)
    | ⟨2, _⟩ => (p.1, ⟨0, by omega⟩)
  loop01 p := by
    rcases p with ⟨⟨x, y, z⟩, d⟩
    fin_cases d <;> rfl
  loop12 p := by
    rcases p with ⟨⟨x, y, z⟩, d⟩
    fin_cases d <;> rfl
  loop23 p := by
    rcases p with ⟨⟨x, y, z⟩, d⟩
    fin_cases d <;> rfl
  loop30 p := by
    rcases p with ⟨⟨x, y, z⟩, d⟩
    fin_cases d <;> rfl

/-- Spatial link configuration space `Σ = S.Edge → SU2Mat`. -/
abbrev SpatialConfig (S : SpatialSlice) : Type := S.Edge → SU2Mat

/-- Spatial gauge transformation group `G_slice = S.Site → SU2Mat`. -/
abbrev GaugeGroup (S : SpatialSlice) : Type := S.Site → SU2Mat

/-- Canonical product Haar probability measure `μ_slice = ∏_{e ∈ S.Edge} dH(U_e)`. -/
def sliceHaar (S : SpatialSlice) : Measure (SpatialConfig S) :=
  Measure.pi (fun _ : S.Edge => su2Haar)

/-- Canonical product Haar probability measure on spatial gauge transformations `G_slice`. -/
def gaugeHaar (S : SpatialSlice) : Measure (GaugeGroup S) :=
  Measure.pi (fun _ : S.Site => su2Haar)

instance isProbabilityMeasure_sliceHaar (S : SpatialSlice) :
    IsProbabilityMeasure (sliceHaar S) := by
  unfold sliceHaar; infer_instance

instance isProbabilityMeasure_gaugeHaar (S : SpatialSlice) :
    IsProbabilityMeasure (gaugeHaar S) := by
  unfold gaugeHaar; infer_instance

instance isOpenPosMeasure_sliceHaar (S : SpatialSlice) :
    Measure.IsOpenPosMeasure (sliceHaar S) := by
  unfold sliceHaar; infer_instance

/-- Plaquette holonomy `U_p = U_{p0} U_{p1} U_{p2}⁻¹ U_{p3}⁻¹ ∈ SU2Mat`. -/
def plaqHolonomy (S : SpatialSlice) (U : SpatialConfig S) (p : S.Plaq) : SU2Mat :=
  U (S.p0 p) * U (S.p1 p) * (U (S.p2 p))⁻¹ * (U (S.p3 p))⁻¹

/-- Exact spatial Wilson action `S_spatial(U) = ∑_{p ∈ S.Plaq} halfReTr(U_p)`. -/
def spatialWilsonAction (S : SpatialSlice) (U : SpatialConfig S) : ℝ :=
  ∑ p : S.Plaq, halfReTr (plaqHolonomy S U p)

/-- Temporal-gauge inter-slice kinetic coupling
    `K_kin(U, U') = ∑_{e ∈ S.Edge} halfReTr(U_e * (U'_e)⁻¹)`. -/
def interSliceKinetic (S : SpatialSlice) (U U' : SpatialConfig S) : ℝ :=
  ∑ e : S.Edge, halfReTr (U e * (U' e)⁻¹)

/-- **Exact Temporal-Gauge Inter-Slice Physical `SU(2)` Wilson Kernel:**
    `K(U, U') = exp((β/2) S_spatial(U)) * exp(β ∑_{e_s} halfReTr(U_{e_s} (U'_{e_s})⁻¹)) * exp((β/2) S_spatial(U'))`. -/
def wilsonTransferKernel (S : SpatialSlice) (β : ℝ) (U U' : SpatialConfig S) : ℝ :=
  Real.exp ((β / 2) * spatialWilsonAction S U) *
    Real.exp (β * interSliceKinetic S U U') *
    Real.exp ((β / 2) * spatialWilsonAction S U')

/-- Explicit positive lower-bound constant `c_min = exp(-β (|P| + |E|))`. -/
def kernelCMin (S : SpatialSlice) (β : ℝ) : ℝ :=
  Real.exp (-β * ((Fintype.card S.Plaq : ℝ) + (Fintype.card S.Edge : ℝ)))

/-- Explicit positive upper-bound constant `c_max = exp(β (|P| + |E|))`. -/
def kernelCMax (S : SpatialSlice) (β : ℝ) : ℝ :=
  Real.exp (β * ((Fintype.card S.Plaq : ℝ) + (Fintype.card S.Edge : ℝ)))

lemma kernelCMin_pos (S : SpatialSlice) (β : ℝ) : 0 < kernelCMin S β :=
  Real.exp_pos _

lemma kernelCMax_pos (S : SpatialSlice) (β : ℝ) : 0 < kernelCMax S β :=
  Real.exp_pos _

lemma kernelCMin_le_kernelCMax (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β) :
    kernelCMin S β ≤ kernelCMax S β := by
  unfold kernelCMin kernelCMax
  refine Real.exp_le_exp.mpr ?_
  have hcard : (0 : ℝ) ≤ (Fintype.card S.Plaq : ℝ) + (Fintype.card S.Edge : ℝ) := by positivity
  nlinarith

lemma continuous_plaqHolonomy (S : SpatialSlice) (p : S.Plaq) :
    Continuous (fun U : SpatialConfig S => plaqHolonomy S U p) := by
  unfold plaqHolonomy
  exact (((continuous_apply (S.p0 p)).mul (continuous_apply (S.p1 p))).mul
    (continuous_apply (S.p2 p)).inv).mul (continuous_apply (S.p3 p)).inv

lemma continuous_spatialWilsonAction (S : SpatialSlice) :
    Continuous (spatialWilsonAction S) := by
  unfold spatialWilsonAction
  exact continuous_finsetSum Finset.univ fun p _ =>
    continuous_halfReTr.comp (continuous_plaqHolonomy S p)

lemma continuous_interSliceKinetic (S : SpatialSlice) :
    Continuous (Function.uncurry (interSliceKinetic S)) := by
  unfold Function.uncurry interSliceKinetic
  exact continuous_finsetSum Finset.univ fun e _ =>
    continuous_halfReTr.comp
      (((continuous_apply e).comp continuous_fst).mul
        (((continuous_apply e).comp continuous_snd).inv))

lemma continuous_interSliceKinetic_right (S : SpatialSlice) (U : SpatialConfig S) :
    Continuous (fun V : SpatialConfig S => interSliceKinetic S U V) := by
  unfold interSliceKinetic
  exact continuous_finsetSum Finset.univ fun e _ =>
    continuous_halfReTr.comp (continuous_const.mul (continuous_apply e).inv)

theorem continuous_wilsonTransferKernel (S : SpatialSlice) (β : ℝ) :
    Continuous (Function.uncurry (wilsonTransferKernel S β)) := by
  unfold Function.uncurry wilsonTransferKernel
  refine ((Real.continuous_exp.comp
    (continuous_const.mul ((continuous_spatialWilsonAction S).comp continuous_fst))).mul
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_interSliceKinetic S)))).mul
    (Real.continuous_exp.comp
      (continuous_const.mul ((continuous_spatialWilsonAction S).comp continuous_snd)))

lemma measurable_plaqHolonomy (S : SpatialSlice) (p : S.Plaq) :
    Measurable (fun U : SpatialConfig S => plaqHolonomy S U p) := by
  unfold plaqHolonomy
  exact (((measurable_pi_apply (S.p0 p)).mul (measurable_pi_apply (S.p1 p))).mul
    (measurable_pi_apply (S.p2 p)).inv).mul (measurable_pi_apply (S.p3 p)).inv

lemma measurable_spatialWilsonAction (S : SpatialSlice) :
    Measurable (spatialWilsonAction S) := by
  unfold spatialWilsonAction
  exact Finset.measurable_sum Finset.univ fun p _ =>
    measurable_halfReTr.comp (measurable_plaqHolonomy S p)

lemma measurable_interSliceKinetic (S : SpatialSlice) :
    Measurable (Function.uncurry (interSliceKinetic S)) := by
  unfold Function.uncurry interSliceKinetic
  exact Finset.measurable_sum Finset.univ fun e _ =>
    measurable_halfReTr.comp
      (((measurable_pi_apply e).comp measurable_fst).mul
        (((measurable_pi_apply e).comp measurable_snd).inv))

lemma measurable_interSliceKinetic_right (S : SpatialSlice) (U : SpatialConfig S) :
    Measurable (fun V : SpatialConfig S => interSliceKinetic S U V) := by
  unfold interSliceKinetic
  exact Finset.measurable_sum Finset.univ fun e _ =>
    measurable_halfReTr.comp (measurable_const.mul (measurable_pi_apply e).inv)

lemma measurable_wilsonTransferKernel (S : SpatialSlice) (β : ℝ) :
    Measurable (Function.uncurry (wilsonTransferKernel S β)) := by
  unfold Function.uncurry wilsonTransferKernel
  exact ((Real.continuous_exp.measurable.comp
    (measurable_const.mul ((measurable_spatialWilsonAction S).comp measurable_fst))).mul
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_interSliceKinetic S)))).mul
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul ((measurable_spatialWilsonAction S).comp measurable_snd)))

lemma measurable_wilsonTransferKernel_right (S : SpatialSlice) (β : ℝ) (U : SpatialConfig S) :
    Measurable (fun V : SpatialConfig S => wilsonTransferKernel S β U V) := by
  unfold wilsonTransferKernel
  exact (measurable_const.mul (Real.continuous_exp.measurable.comp
    (measurable_const.mul (measurable_interSliceKinetic_right S U)))).mul
    (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_spatialWilsonAction S)))

lemma measurable_wilsonTransferKernel_comp {α : Type*} [MeasurableSpace α]
    (S : SpatialSlice) (β : ℝ) {f g : α → SpatialConfig S}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => wilsonTransferKernel S β (f x) (g x)) := by
  unfold wilsonTransferKernel
  refine ((Real.continuous_exp.measurable.comp
    (measurable_const.mul ((measurable_spatialWilsonAction S).comp hf))).mul
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul ?_))).mul
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul ((measurable_spatialWilsonAction S).comp hg)))
  unfold interSliceKinetic
  exact Finset.measurable_sum Finset.univ fun e _ =>
    measurable_halfReTr.comp
      (((measurable_pi_apply e).comp hf).mul (((measurable_pi_apply e).comp hg).inv))

theorem wilsonTransferKernel_pos (S : SpatialSlice) (β : ℝ) (U U' : SpatialConfig S) :
    0 < wilsonTransferKernel S β U U' := by
  unfold wilsonTransferKernel
  positivity

theorem interSliceKinetic_symm (S : SpatialSlice) (U U' : SpatialConfig S) :
    interSliceKinetic S U U' = interSliceKinetic S U' U := by
  unfold interSliceKinetic
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← halfReTr_inv (U e * (U' e)⁻¹)]
  simp [mul_inv_rev]

theorem wilsonTransferKernel_symm (S : SpatialSlice) (β : ℝ) (U U' : SpatialConfig S) :
    wilsonTransferKernel S β U U' = wilsonTransferKernel S β U' U := by
  unfold wilsonTransferKernel
  rw [interSliceKinetic_symm]
  ring

lemma abs_spatialWilsonAction_le (S : SpatialSlice) (U : SpatialConfig S) :
    |spatialWilsonAction S U| ≤ (Fintype.card S.Plaq : ℝ) := by
  unfold spatialWilsonAction
  calc
    |∑ p : S.Plaq, halfReTr (plaqHolonomy S U p)|
        ≤ ∑ p : S.Plaq, |halfReTr (plaqHolonomy S U p)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : S.Plaq, (1 : ℝ) :=
          Finset.sum_le_sum fun p _ => abs_le.mpr (halfReTr_mem_Icc _)
    _ = (Fintype.card S.Plaq : ℝ) := by simp

lemma abs_interSliceKinetic_le (S : SpatialSlice) (U U' : SpatialConfig S) :
    |interSliceKinetic S U U'| ≤ (Fintype.card S.Edge : ℝ) := by
  unfold interSliceKinetic
  calc
    |∑ e : S.Edge, halfReTr (U e * (U' e)⁻¹)|
        ≤ ∑ e : S.Edge, |halfReTr (U e * (U' e)⁻¹)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e : S.Edge, (1 : ℝ) :=
          Finset.sum_le_sum fun e _ => abs_le.mpr (halfReTr_mem_Icc _)
    _ = (Fintype.card S.Edge : ℝ) := by simp

/-- **Explicit Uniform Two-Sided Bounds on `wilsonTransferKernel`:**
    For `β ≥ 0` and all `U, U' : SpatialConfig S`,
    `0 < c_min S β ≤ K(U, U') ≤ c_max S β`. -/
theorem wilsonTransferKernel_bounds (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β)
    (U U' : SpatialConfig S) :
    kernelCMin S β ≤ wilsonTransferKernel S β U U' ∧
      wilsonTransferKernel S β U U' ≤ kernelCMax S β := by
  have hU := abs_le.mp (abs_spatialWilsonAction_le S U)
  have hU' := abs_le.mp (abs_spatialWilsonAction_le S U')
  have hK := abs_le.mp (abs_interSliceKinetic_le S U U')
  have hexp : wilsonTransferKernel S β U U' =
      Real.exp ((β / 2) * spatialWilsonAction S U + β * interSliceKinetic S U U' +
        (β / 2) * spatialWilsonAction S U') := by
    unfold wilsonTransferKernel
    rw [← Real.exp_add, ← Real.exp_add]
  rw [hexp]
  unfold kernelCMin kernelCMax
  constructor
  · exact Real.exp_le_exp.mpr (by nlinarith [hU.1, hU'.1, hK.1])
  · exact Real.exp_le_exp.mpr (by nlinarith [hU.2, hU'.2, hK.2])

/-- General two-sided bounds for arbitrary `β : ℝ` using `|β|`. -/
theorem wilsonTransferKernel_bounds_abs (S : SpatialSlice) (β : ℝ) (U U' : SpatialConfig S) :
    kernelCMin S |β| ≤ wilsonTransferKernel S β U U' ∧
      wilsonTransferKernel S β U U' ≤ kernelCMax S |β| := by
  have hU := abs_le.mp (abs_spatialWilsonAction_le S U)
  have hU' := abs_le.mp (abs_spatialWilsonAction_le S U')
  have hK := abs_le.mp (abs_interSliceKinetic_le S U U')
  have hexp : wilsonTransferKernel S β U U' =
      Real.exp ((β / 2) * spatialWilsonAction S U + β * interSliceKinetic S U U' +
        (β / 2) * spatialWilsonAction S U') := by
    unfold wilsonTransferKernel
    rw [← Real.exp_add, ← Real.exp_add]
  rw [hexp]
  unfold kernelCMin kernelCMax
  have h1 : |β / 2 * spatialWilsonAction S U| ≤ |β| / 2 * (Fintype.card S.Plaq : ℝ) := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (abs_spatialWilsonAction_le S U) (by positivity)
  have h2 : |β / 2 * spatialWilsonAction S U'| ≤ |β| / 2 * (Fintype.card S.Plaq : ℝ) := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (abs_spatialWilsonAction_le S U') (by positivity)
  have h3 : |β * interSliceKinetic S U U'| ≤ |β| * (Fintype.card S.Edge : ℝ) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_interSliceKinetic_le S U U') (abs_nonneg β)
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  have h3' := abs_le.mp h3
  constructor
  · exact Real.exp_le_exp.mpr (by linarith)
  · exact Real.exp_le_exp.mpr (by linarith)

/-- Package `wilsonTransferKernel S β` as a `BoundedMeasurableKernel (SpatialConfig S)`. -/
def wilsonTransferKernelBM (S : SpatialSlice) (β : ℝ) :
    BoundedMeasurableKernel (SpatialConfig S) where
  toFun := wilsonTransferKernel S β
  measurable' := measurable_wilsonTransferKernel S β
  bounded' :=
    ⟨kernelCMax S |β|, fun U U' => by
      rw [abs_of_pos (wilsonTransferKernel_pos S β U U')]
      exact (wilsonTransferKernel_bounds_abs S β U U').2⟩

/-- **Hilbert–Schmidt Finiteness of `wilsonTransferKernel`:**
    `∫ U, ∫ U', (K(U, U'))² ∂μ ∂μ ≤ (c_max S β)² < ∞`. -/
theorem wilsonTransferKernel_hilbertSchmidt (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β) :
    ∫ U, (∫ U', (wilsonTransferKernel S β U U') ^ 2 ∂(sliceHaar S)) ∂(sliceHaar S) ≤
      (kernelCMax S β) ^ 2 := by
  have hrow : ∀ U, ∫ U', (wilsonTransferKernel S β U U') ^ 2 ∂(sliceHaar S) ≤
      (kernelCMax S β) ^ 2 := by
    intro U
    have hmeas : Measurable (fun U' => (wilsonTransferKernel S β U U') ^ 2) :=
      ((measurable_wilsonTransferKernel S β).comp
        (measurable_const.prodMk measurable_id)).pow_const 2
    have hint : Integrable (fun U' => (wilsonTransferKernel S β U U') ^ 2) (sliceHaar S) := by
      refine Integrable.of_bound hmeas.aestronglyMeasurable ((kernelCMax S β) ^ 2)
        (Eventually.of_forall fun U' => ?_)
      rw [Real.norm_eq_abs, abs_pow, abs_of_pos (wilsonTransferKernel_pos S β U U')]
      exact pow_le_pow_left₀ (wilsonTransferKernel_pos S β U U').le
        (wilsonTransferKernel_bounds S hβ U U').2 2
    calc
      ∫ U', (wilsonTransferKernel S β U U') ^ 2 ∂(sliceHaar S)
          ≤ ∫ _U', (kernelCMax S β) ^ 2 ∂(sliceHaar S) :=
            integral_mono hint (integrable_const _) fun U' =>
              pow_le_pow_left₀ (wilsonTransferKernel_pos S β U U').le
                (wilsonTransferKernel_bounds S hβ U U').2 2
      _ = (kernelCMax S β) ^ 2 := by simp [integral_const, probReal_univ]
  have hprod_meas : Measurable (fun p : SpatialConfig S × SpatialConfig S =>
      (wilsonTransferKernel S β p.1 p.2) ^ 2) :=
    (measurable_wilsonTransferKernel S β).pow_const 2
  have houter_int : Integrable
      (fun U => ∫ U', (wilsonTransferKernel S β U U') ^ 2 ∂(sliceHaar S)) (sliceHaar S) := by
    refine Integrable.of_bound hprod_meas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      ((kernelCMax S β) ^ 2) (Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact hrow U
  calc
    ∫ U, (∫ U', (wilsonTransferKernel S β U U') ^ 2 ∂(sliceHaar S)) ∂(sliceHaar S)
        ≤ ∫ _U, (kernelCMax S β) ^ 2 ∂(sliceHaar S) :=
          integral_mono houter_int (integrable_const _) hrow
    _ = (kernelCMax S β) ^ 2 := by simp [integral_const, probReal_univ]

-- ============================================================================
-- Section 1b: Spatial Gauge Action, Invariance & Gauge Projection `P_phys`
-- ============================================================================

/-- Spatial gauge transformation `(g · U)_e = g(src e) * U_e * g(dst e)⁻¹`. -/
def gaugeAct (S : SpatialSlice) (g : GaugeGroup S) (U : SpatialConfig S) : SpatialConfig S :=
  fun e => g (S.src e) * U e * (g (S.dst e))⁻¹

lemma continuous_gaugeAct (S : SpatialSlice) (g : GaugeGroup S) :
    Continuous (gaugeAct S g) := by
  rw [continuous_pi_iff]
  intro e
  exact (continuous_const.mul (continuous_apply e)).mul continuous_const

lemma continuous_gaugeAct_uncurry (S : SpatialSlice) :
    Continuous (fun p : GaugeGroup S × SpatialConfig S => gaugeAct S p.1 p.2) := by
  rw [continuous_pi_iff]
  intro e
  exact (((continuous_apply (S.src e)).comp continuous_fst).mul
    ((continuous_apply e).comp continuous_snd)).mul
    (((continuous_apply (S.dst e)).comp continuous_fst).inv)

lemma measurable_gaugeAct (S : SpatialSlice) (g : GaugeGroup S) :
    Measurable (gaugeAct S g) := by
  rw [measurable_pi_iff]
  intro e
  exact (measurable_const.mul (measurable_pi_apply e)).mul measurable_const

lemma measurable_gaugeAct_swap (S : SpatialSlice) :
    Measurable (fun p : SpatialConfig S × GaugeGroup S => gaugeAct S p.2 p.1) := by
  rw [measurable_pi_iff]
  intro e
  exact (((measurable_pi_apply (S.src e)).comp measurable_snd).mul
    ((measurable_pi_apply e).comp measurable_fst)).mul
    (((measurable_pi_apply (S.dst e)).comp measurable_snd).inv)

lemma measurable_gaugeAct_left (S : SpatialSlice) (U : SpatialConfig S) :
    Measurable (fun g : GaugeGroup S => gaugeAct S g U) := by
  rw [measurable_pi_iff]
  intro e
  exact ((measurable_pi_apply (S.src e)).mul measurable_const).mul
    (measurable_pi_apply (S.dst e)).inv

lemma gaugeAct_mul (S : SpatialSlice) (g h : GaugeGroup S) (U : SpatialConfig S) :
    gaugeAct S (fun x => g x * h x) U = gaugeAct S g (gaugeAct S h U) := by
  funext e
  unfold gaugeAct
  group

/-- Each spatial gauge transformation preserves the product Haar measure `sliceHaar S`. -/
theorem measurePreserving_gaugeAct (S : SpatialSlice) (g : GaugeGroup S) :
    MeasurePreserving (gaugeAct S g) (sliceHaar S) (sliceHaar S) := by
  unfold sliceHaar gaugeAct
  have hcomp : ∀ e : S.Edge,
      MeasurePreserving (fun u : SU2Mat => g (S.src e) * u * (g (S.dst e))⁻¹) su2Haar su2Haar := by
    intro e
    have hL : MeasurePreserving (fun u : SU2Mat => g (S.src e) * u) su2Haar su2Haar :=
      measurePreserving_mul_left su2Haar (g (S.src e))
    have hR : MeasurePreserving (fun u : SU2Mat => u * (g (S.dst e))⁻¹) su2Haar su2Haar :=
      measurePreserving_mul_right su2Haar (g (S.dst e))⁻¹
    exact hR.comp hL
  refine ⟨measurable_gaugeAct S g, ?_⟩
  exact (Measure.pi_map_pi (fun e => (hcomp e).measurable.aemeasurable)).trans
    (by congr 1; funext e; exact (hcomp e).map_eq)

/-- Exact spatial gauge invariance of plaquette holonomy trace. -/
theorem halfReTr_plaqHolonomy_gauge_invariant (S : SpatialSlice)
    (g : GaugeGroup S) (U : SpatialConfig S) (p : S.Plaq) :
    halfReTr (plaqHolonomy S (gaugeAct S g U) p) = halfReTr (plaqHolonomy S U p) := by
  unfold plaqHolonomy gaugeAct
  have hconj :
      (g (S.src (S.p0 p)) * U (S.p0 p) * (g (S.dst (S.p0 p)))⁻¹) *
        (g (S.src (S.p1 p)) * U (S.p1 p) * (g (S.dst (S.p1 p)))⁻¹) *
        (g (S.src (S.p2 p)) * U (S.p2 p) * (g (S.dst (S.p2 p)))⁻¹)⁻¹ *
        (g (S.src (S.p3 p)) * U (S.p3 p) * (g (S.dst (S.p3 p)))⁻¹)⁻¹ =
      g (S.src (S.p0 p)) *
        (U (S.p0 p) * U (S.p1 p) * (U (S.p2 p))⁻¹ * (U (S.p3 p))⁻¹) *
        (g (S.src (S.p0 p)))⁻¹ := by
    rw [S.loop01 p, S.loop12 p, S.loop23 p, S.loop30 p]
    group
  rw [hconj, halfReTr_conj]

theorem spatialWilsonAction_gauge_invariant (S : SpatialSlice)
    (g : GaugeGroup S) (U : SpatialConfig S) :
    spatialWilsonAction S (gaugeAct S g U) = spatialWilsonAction S U := by
  unfold spatialWilsonAction
  exact Finset.sum_congr rfl fun p _ => halfReTr_plaqHolonomy_gauge_invariant S g U p

theorem interSliceKinetic_gauge_invariant (S : SpatialSlice)
    (g : GaugeGroup S) (U U' : SpatialConfig S) :
    interSliceKinetic S (gaugeAct S g U) (gaugeAct S g U') = interSliceKinetic S U U' := by
  unfold interSliceKinetic gaugeAct
  refine Finset.sum_congr rfl fun e _ => ?_
  have hconj :
      (g (S.src e) * U e * (g (S.dst e))⁻¹) * (g (S.src e) * U' e * (g (S.dst e))⁻¹)⁻¹ =
        g (S.src e) * (U e * (U' e)⁻¹) * (g (S.src e))⁻¹ := by
    group
  rw [hconj, halfReTr_conj]

/-- **Exact Spatial Gauge Invariance of `wilsonTransferKernel`:**
    `K(g · U, g · U') = K(U, U')` for every spatial gauge transformation `g`. -/
theorem wilsonTransferKernel_gauge_invariant (S : SpatialSlice) (β : ℝ)
    (g : GaugeGroup S) (U U' : SpatialConfig S) :
    wilsonTransferKernel S β (gaugeAct S g U) (gaugeAct S g U') =
      wilsonTransferKernel S β U U' := by
  unfold wilsonTransferKernel
  rw [spatialWilsonAction_gauge_invariant, spatialWilsonAction_gauge_invariant,
    interSliceKinetic_gauge_invariant]

/-- Spatial gauge action `U_g` on bounded measurable observables: `(U_g f)(U) = f(g · U)`. -/
def gaugeRepObs (S : SpatialSlice) (g : GaugeGroup S)
    (f : BoundedMeasurableObs (SpatialConfig S)) : BoundedMeasurableObs (SpatialConfig S) where
  toFun U := f (gaugeAct S g U)
  measurable' := f.measurable'.comp (measurable_gaugeAct S g)
  bounded' := by
    rcases f.bounded' with ⟨M, hM⟩
    exact ⟨M, fun U => hM (gaugeAct S g U)⟩

/-- Predicate: `f` lies in the physical spatial gauge-invariant subspace `H_phys`. -/
def IsGaugeInvariantObs (S : SpatialSlice) (f : BoundedMeasurableObs (SpatialConfig S)) : Prop :=
  ∀ (g : GaugeGroup S) (U : SpatialConfig S), f (gaugeAct S g U) = f U

/-- **Canonical Physical Transfer Operator `T` on `BoundedMeasurableObs (SpatialConfig S)`:**
    `(transferOp S β f) U = ∫ V, K(U, V) * f V ∂(sliceHaar S)`. -/
def transferOp (S : SpatialSlice) (β : ℝ) :
    BoundedMeasurableObs (SpatialConfig S) →ₗ[ℝ] BoundedMeasurableObs (SpatialConfig S) :=
  kernelOp (sliceHaar S) (wilsonTransferKernelBM S β)

@[simp] lemma transferOp_apply (S : SpatialSlice) (β : ℝ)
    (f : BoundedMeasurableObs (SpatialConfig S)) (U : SpatialConfig S) :
    transferOp S β f U = ∫ V, wilsonTransferKernel S β U V * f V ∂(sliceHaar S) := rfl

theorem transferOp_selfAdjoint (S : SpatialSlice) (β : ℝ)
    (f g : BoundedMeasurableObs (SpatialConfig S)) :
    l2Inner (sliceHaar S) f (transferOp S β g) =
      l2Inner (sliceHaar S) (transferOp S β f) g := by
  unfold transferOp
  rw [l2Inner_kernelOp_eq_osKernelPairing, l2Inner_comm, l2Inner_kernelOp_eq_osKernelPairing]
  exact osKernelPairing_symm (sliceHaar S) (wilsonTransferKernelBM S β)
    (wilsonTransferKernel_symm S β) f g

theorem transferOp_l2Norm_le (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β)
    (f : BoundedMeasurableObs (SpatialConfig S)) :
    l2Norm (sliceHaar S) (transferOp S β f) ≤ kernelCMax S β * l2Norm (sliceHaar S) f := by
  unfold transferOp
  have h := kernelOp_l2Norm_le (sliceHaar S) (wilsonTransferKernelBM S β)
    (kernelCMax_pos S β).le (fun U V => by
      change |wilsonTransferKernel S β U V| ≤ kernelCMax S β
      rw [abs_of_pos (wilsonTransferKernel_pos S β U V)]
      exact (wilsonTransferKernel_bounds S hβ U V).2) f
  simpa [measure_univ] using h

/-- **Exact Gauge Commutation of `T`:** `T (U_g f) = U_g (T f)`. -/
theorem transferOp_commutes_gauge (S : SpatialSlice) (β : ℝ)
    (g : GaugeGroup S) (f : BoundedMeasurableObs (SpatialConfig S)) :
    transferOp S β (gaugeRepObs S g f) = gaugeRepObs S g (transferOp S β f) := by
  ext U
  have hmp := measurePreserving_gaugeAct S g
  change (∫ V, wilsonTransferKernel S β U V * f (gaugeAct S g V) ∂(sliceHaar S)) =
    ∫ W, wilsonTransferKernel S β (gaugeAct S g U) W * f W ∂(sliceHaar S)
  have hrew :
      (fun V => wilsonTransferKernel S β U V * f (gaugeAct S g V)) =
        fun V => (fun W => wilsonTransferKernel S β (gaugeAct S g U) W * f W) (gaugeAct S g V) := by
    funext V
    dsimp only
    rw [wilsonTransferKernel_gauge_invariant S β g U V]
  rw [hrew]
  have hint : Integrable (fun W => wilsonTransferKernel S β (gaugeAct S g U) W * f W) (sliceHaar S) :=
    kernelOp_integrable_right (sliceHaar S) (wilsonTransferKernelBM S β) f (gaugeAct S g U)
  have hmap := integral_map (μ := sliceHaar S)
    (f := fun W => wilsonTransferKernel S β (gaugeAct S g U) W * f W)
    hmp.measurable.aemeasurable (by simpa [hmp.map_eq] using hint.aestronglyMeasurable)
  rw [hmp.map_eq] at hmap
  exact hmap.symm

/-- **`T` leaves the physical gauge-invariant subspace `H_phys` invariant.** -/
theorem transferOp_preserves_gaugeInvariant (S : SpatialSlice) (β : ℝ)
    (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f) :
    IsGaugeInvariantObs S (transferOp S β f) := by
  intro g U
  have hcomm := congrArg (fun h : BoundedMeasurableObs (SpatialConfig S) => h U)
    (transferOp_commutes_gauge S β g f)
  have hEq : gaugeRepObs S g f = f := by
    ext V; exact hf g V
  rw [hEq] at hcomm
  exact hcomm.symm

/-- **Spatial Gauge-Invariant Orthogonal Projection `P_phys`:**
    `(gaugeProj S f) U = ∫ g, f (g · U) ∂(gaugeHaar S)`. -/
def gaugeProjFun (S : SpatialSlice) (f : BoundedMeasurableObs (SpatialConfig S)) :
    BoundedMeasurableObs (SpatialConfig S) where
  toFun U := ∫ g, f (gaugeAct S g U) ∂(gaugeHaar S)
  measurable' := by
    have hprod : Measurable (fun p : SpatialConfig S × GaugeGroup S => f (gaugeAct S p.2 p.1)) :=
      f.measurable'.comp (measurable_gaugeAct_swap S)
    exact hprod.stronglyMeasurable.integral_prod_right'.measurable
  bounded' := by
    rcases f.nonneg_bound with ⟨Mf, _, hMf⟩
    refine ⟨Mf, fun U => ?_⟩
    calc
      |∫ g, f (gaugeAct S g U) ∂(gaugeHaar S)|
          = ‖∫ g, f (gaugeAct S g U) ∂(gaugeHaar S)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ g, ‖f (gaugeAct S g U)‖ ∂(gaugeHaar S) := norm_integral_le_integral_norm _
      _ ≤ ∫ _g, Mf ∂(gaugeHaar S) :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (integrable_const Mf) (Eventually.of_forall fun g => hMf (gaugeAct S g U))
      _ = Mf := by simp [integral_const, probReal_univ]

lemma integrable_gaugeAct_obs (S : SpatialSlice)
    (f : BoundedMeasurableObs (SpatialConfig S)) (U : SpatialConfig S) :
    Integrable (fun g : GaugeGroup S => f (gaugeAct S g U)) (gaugeHaar S) := by
  rcases f.nonneg_bound with ⟨Mf, _, hMf⟩
  have hmeas : Measurable (fun g : GaugeGroup S => f (gaugeAct S g U)) :=
    f.measurable'.comp (measurable_gaugeAct_left S U)
  exact Integrable.of_bound hmeas.aestronglyMeasurable Mf
    (Eventually.of_forall fun g => hMf (gaugeAct S g U))

/-- Linear gauge projection `P_phys : BoundedMeasurableObs →ₗ[ℝ] BoundedMeasurableObs`. -/
def gaugeProj (S : SpatialSlice) :
    BoundedMeasurableObs (SpatialConfig S) →ₗ[ℝ] BoundedMeasurableObs (SpatialConfig S) where
  toFun := gaugeProjFun S
  map_add' f₁ f₂ := by
    ext U
    change (∫ g, (f₁ (gaugeAct S g U) + f₂ (gaugeAct S g U)) ∂(gaugeHaar S)) = _
    exact integral_add (integrable_gaugeAct_obs S f₁ U) (integrable_gaugeAct_obs S f₂ U)
  map_smul' r f := by
    ext U
    change (∫ g, r * f (gaugeAct S g U) ∂(gaugeHaar S)) = r * ∫ g, f (gaugeAct S g U) ∂(gaugeHaar S)
    exact integral_const_mul r _

@[simp] lemma gaugeProj_apply (S : SpatialSlice)
    (f : BoundedMeasurableObs (SpatialConfig S)) (U : SpatialConfig S) :
    gaugeProj S f U = ∫ g, f (gaugeAct S g U) ∂(gaugeHaar S) := rfl

/-- Right multiplication on `GaugeGroup S` preserves `gaugeHaar S`. -/
lemma measurePreserving_gaugeMulRight (S : SpatialSlice) (h : GaugeGroup S) :
    MeasurePreserving (fun g : GaugeGroup S => fun x => g x * h x) (gaugeHaar S) (gaugeHaar S) := by
  unfold gaugeHaar
  have hcomp : ∀ x : S.Site,
      MeasurePreserving (fun u : SU2Mat => u * h x) su2Haar su2Haar :=
    fun x => measurePreserving_mul_right su2Haar (h x)
  have hmeas : Measurable (fun g : GaugeGroup S => fun x => g x * h x) := by
    rw [measurable_pi_iff]
    intro x
    exact (continuous_mul_const (h x)).measurable.comp (measurable_pi_apply x)
  refine ⟨hmeas, ?_⟩
  exact (Measure.pi_map_pi (fun x => (hcomp x).measurable.aemeasurable)).trans
    (by congr 1; funext x; exact (hcomp x).map_eq)

/-- Inversion on `GaugeGroup S` preserves `gaugeHaar S` (since `SU2Mat` is unimodular compact). -/
lemma measurePreserving_inv_su2Haar :
    MeasurePreserving (fun u : SU2Mat => u⁻¹) su2Haar su2Haar := by
  have hinv_prob : IsProbabilityMeasure (Measure.map (fun u : SU2Mat => u⁻¹) su2Haar) :=
    Measure.isProbabilityMeasure_map continuous_inv.measurable.aemeasurable
  have hinv_left : (Measure.map (fun u : SU2Mat => u⁻¹) su2Haar).IsMulLeftInvariant := by
    constructor
    intro g
    rw [Measure.map_map (continuous_const_mul g).measurable continuous_inv.measurable]
    have heq : ((fun u : SU2Mat => g * u) ∘ fun u => u⁻¹) =
        ((fun u : SU2Mat => u⁻¹) ∘ fun u => u * g⁻¹) := by
      funext u; simp [mul_inv_rev]
    rw [heq, ← Measure.map_map continuous_inv.measurable (continuous_mul_const g⁻¹).measurable,
      (measurePreserving_mul_right su2Haar g⁻¹).map_eq]
  exact ⟨continuous_inv.measurable, su2Haar_unique _⟩

lemma measurePreserving_gaugeInv (S : SpatialSlice) :
    MeasurePreserving (fun g : GaugeGroup S => fun x => (g x)⁻¹) (gaugeHaar S) (gaugeHaar S) := by
  unfold gaugeHaar
  have hmeas : Measurable (fun g : GaugeGroup S => fun x => (g x)⁻¹) := by
    rw [measurable_pi_iff]
    intro x
    exact continuous_inv.measurable.comp (measurable_pi_apply x)
  refine ⟨hmeas, ?_⟩
  exact (Measure.pi_map_pi (fun _ => measurePreserving_inv_su2Haar.measurable.aemeasurable)).trans
    (by congr 1; funext _; exact measurePreserving_inv_su2Haar.map_eq)

/-- `P_phys f` is always spatial gauge-invariant. -/
theorem gaugeProj_gauge_invariant (S : SpatialSlice)
    (f : BoundedMeasurableObs (SpatialConfig S)) :
    IsGaugeInvariantObs S (gaugeProj S f) := by
  intro h U
  simp only [gaugeProj_apply]
  have hmp := measurePreserving_gaugeMulRight S h
  have hrew : (fun g : GaugeGroup S => f (gaugeAct S g (gaugeAct S h U))) =
      fun g => (fun k => f (gaugeAct S k U)) (fun x => g x * h x) := by
    funext g; dsimp only; rw [gaugeAct_mul]
  rw [hrew]
  have hint := integrable_gaugeAct_obs S f U
  have hmap := integral_map (μ := gaugeHaar S) (f := fun k => f (gaugeAct S k U))
    hmp.measurable.aemeasurable (by simpa [hmp.map_eq] using hint.aestronglyMeasurable)
  rw [hmp.map_eq] at hmap
  exact hmap.symm

/-- `P_phys` fixes every gauge-invariant observable. -/
theorem gaugeProj_eq_self_of_invariant (S : SpatialSlice)
    (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f) :
    gaugeProj S f = f := by
  ext U
  simp only [gaugeProj_apply]
  have heq : (fun g : GaugeGroup S => f (gaugeAct S g U)) = fun _ => f U := by
    funext g; exact hf g U
  rw [heq, integral_const, probReal_univ, one_smul]

/-- Idempotence of `P_phys`: `P_phys (P_phys f) = P_phys f`. -/
theorem gaugeProj_idem (S : SpatialSlice) (f : BoundedMeasurableObs (SpatialConfig S)) :
    gaugeProj S (gaugeProj S f) = gaugeProj S f :=
  gaugeProj_eq_self_of_invariant S (gaugeProj S f) (gaugeProj_gauge_invariant S f)

/-- Self-adjointness of `P_phys` on `L²(sliceHaar S)`:
    `⟨f, P_phys h⟩ = ⟨P_phys f, h⟩`. -/
theorem gaugeProj_selfAdjoint (S : SpatialSlice)
    (f h : BoundedMeasurableObs (SpatialConfig S)) :
    l2Inner (sliceHaar S) f (gaugeProj S h) = l2Inner (sliceHaar S) (gaugeProj S f) h := by
  rcases f.nonneg_bound with ⟨Mf, hMf0, hMf⟩
  rcases h.nonneg_bound with ⟨Mh, _, hMh⟩
  have hprod_int : Integrable (fun p : SpatialConfig S × GaugeGroup S =>
      f p.1 * h (gaugeAct S p.2 p.1)) ((sliceHaar S).prod (gaugeHaar S)) := by
    have hmeas : Measurable (fun p : SpatialConfig S × GaugeGroup S =>
        f p.1 * h (gaugeAct S p.2 p.1)) :=
      (f.measurable'.comp measurable_fst).mul
        (h.measurable'.comp (measurable_gaugeAct_swap S))
    refine Integrable.of_bound hmeas.aestronglyMeasurable (Mf * Mh) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hMf p.1) (hMh _) (abs_nonneg _) hMf0
  have hprod_int2 : Integrable (fun p : SpatialConfig S × GaugeGroup S =>
      f (gaugeAct S p.2 p.1) * h p.1) ((sliceHaar S).prod (gaugeHaar S)) := by
    have hmeas : Measurable (fun p : SpatialConfig S × GaugeGroup S =>
        f (gaugeAct S p.2 p.1) * h p.1) :=
      (f.measurable'.comp (measurable_gaugeAct_swap S)).mul
        (h.measurable'.comp measurable_fst)
    refine Integrable.of_bound hmeas.aestronglyMeasurable (Mf * Mh) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hMf _) (hMh p.1) (abs_nonneg _) hMf0
  unfold l2Inner
  simp only [gaugeProj_apply]
  have hL : (∫ U, f U * (∫ g, h (gaugeAct S g U) ∂(gaugeHaar S)) ∂(sliceHaar S)) =
      ∫ g, (∫ U, f U * h (gaugeAct S g U) ∂(sliceHaar S)) ∂(gaugeHaar S) := by
    have h1 : (∫ U, f U * (∫ g, h (gaugeAct S g U) ∂(gaugeHaar S)) ∂(sliceHaar S)) =
        ∫ U, (∫ g, f U * h (gaugeAct S g U) ∂(gaugeHaar S)) ∂(sliceHaar S) :=
      integral_congr_ae (Eventually.of_forall fun U => (integral_const_mul _ _).symm)
    rw [h1, integral_integral_swap hprod_int]
  have hR : (∫ U, (∫ g, f (gaugeAct S g U) ∂(gaugeHaar S)) * h U ∂(sliceHaar S)) =
      ∫ g, (∫ U, f (gaugeAct S g U) * h U ∂(sliceHaar S)) ∂(gaugeHaar S) := by
    have h1 : (∫ U, (∫ g, f (gaugeAct S g U) ∂(gaugeHaar S)) * h U ∂(sliceHaar S)) =
        ∫ U, (∫ g, f (gaugeAct S g U) * h U ∂(gaugeHaar S)) ∂(sliceHaar S) :=
      integral_congr_ae (Eventually.of_forall fun U => (integral_mul_const _ _).symm)
    rw [h1, integral_integral_swap hprod_int2]
  rw [hL, hR]
  have hinner : ∀ g : GaugeGroup S,
      (∫ U, f U * h (gaugeAct S g U) ∂(sliceHaar S)) =
        ∫ V, f (gaugeAct S (fun x => (g x)⁻¹) V) * h V ∂(sliceHaar S) := by
    intro g
    have hmp := measurePreserving_gaugeAct S g
    have hrew : (fun U => f U * h (gaugeAct S g U)) =
        fun U => (fun V => f (gaugeAct S (fun x => (g x)⁻¹) V) * h V) (gaugeAct S g U) := by
      funext U
      dsimp only
      have hinv : gaugeAct S (fun x => (g x)⁻¹) (gaugeAct S g U) = U := by
        funext e; unfold gaugeAct; group
      rw [hinv]
    rw [hrew]
    have hintV : Integrable (fun V => f (gaugeAct S (fun x => (g x)⁻¹) V) * h V) (sliceHaar S) :=
      ((gaugeRepObs S (fun x => (g x)⁻¹) f) * h).integrable (sliceHaar S)
    have hmap := integral_map (μ := sliceHaar S)
      (f := fun V => f (gaugeAct S (fun x => (g x)⁻¹) V) * h V)
      hmp.measurable.aemeasurable (by simpa [hmp.map_eq] using hintV.aestronglyMeasurable)
    rw [hmp.map_eq] at hmap
    exact hmap.symm
  simp_rw [hinner]
  have hmp_inv := measurePreserving_gaugeInv S
  have hint_g : Integrable (fun g : GaugeGroup S =>
      ∫ V, f (gaugeAct S g V) * h V ∂(sliceHaar S)) (gaugeHaar S) :=
    hprod_int2.integral_prod_right
  have hmap_inv := integral_map (μ := gaugeHaar S)
    (f := fun g : GaugeGroup S => ∫ V, f (gaugeAct S g V) * h V ∂(sliceHaar S))
    hmp_inv.measurable.aemeasurable (by simpa [hmp_inv.map_eq] using hint_g.aestronglyMeasurable)
  rw [hmp_inv.map_eq] at hmap_inv
  exact hmap_inv.symm

/-- **Exact Commutation of `T` and `P_phys`:** `T (P_phys f) = P_phys (T f)`. -/
theorem transferOp_comm_gaugeProj (S : SpatialSlice) (β : ℝ)
    (f : BoundedMeasurableObs (SpatialConfig S)) :
    transferOp S β (gaugeProj S f) = gaugeProj S (transferOp S β f) := by
  ext U
  simp only [transferOp_apply, gaugeProj_apply]
  rcases f.nonneg_bound with ⟨Mf, _, hMf⟩
  have hprod_int : Integrable (fun p : SpatialConfig S × GaugeGroup S =>
      wilsonTransferKernel S β U p.1 * f (gaugeAct S p.2 p.1))
      ((sliceHaar S).prod (gaugeHaar S)) := by
    have hmeas : Measurable (fun p : SpatialConfig S × GaugeGroup S =>
        wilsonTransferKernel S β U p.1 * f (gaugeAct S p.2 p.1)) :=
      ((measurable_wilsonTransferKernel_right S β U).comp measurable_fst).mul
        (f.measurable'.comp (measurable_gaugeAct_swap S))
    refine Integrable.of_bound hmeas.aestronglyMeasurable (kernelCMax S |β| * Mf)
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonTransferKernel_pos S β U p.1)]
    exact mul_le_mul (wilsonTransferKernel_bounds_abs S β U p.1).2 (hMf _) (abs_nonneg _)
      (kernelCMax_pos S |β|).le
  have h1 : (∫ V, wilsonTransferKernel S β U V * (∫ g, f (gaugeAct S g V) ∂(gaugeHaar S)) ∂(sliceHaar S)) =
      ∫ V, (∫ g, wilsonTransferKernel S β U V * f (gaugeAct S g V) ∂(gaugeHaar S)) ∂(sliceHaar S) :=
    integral_congr_ae (Eventually.of_forall fun V => (integral_const_mul _ _).symm)
  rw [h1, integral_integral_swap hprod_int]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  have hcomm := congrArg (fun h : BoundedMeasurableObs (SpatialConfig S) => h U)
    (transferOp_commutes_gauge S β g f)
  exact hcomm

-- ============================================================================
-- Section 2: Exact Path-Integral Correlator Identification (Open & Periodic Time)
-- ============================================================================

/-- Product Haar measure on `N` spatial time slices `Fin N → SpatialConfig S`. -/
def pathHaar (S : SpatialSlice) (N : ℕ) : Measure (Fin N → SpatialConfig S) :=
  Measure.pi (fun _ : Fin N => sliceHaar S)

instance isProbabilityMeasure_pathHaar (S : SpatialSlice) (N : ℕ) :
    IsProbabilityMeasure (pathHaar S N) := by
  unfold pathHaar; infer_instance

/-- Open-boundary `(N + 1)`-slice path-integral Boltzmann weight
    `∏_{t = 0}^{N-1} K(U_t, U_{t+1})`. -/
def openPathWeight (S : SpatialSlice) (β : ℝ) (N : ℕ)
    (U : Fin (N + 1) → SpatialConfig S) : ℝ :=
  ∏ t : Fin N, wilsonTransferKernel S β (U t.castSucc) (U t.succ)

/-- Exact `(N + 1)`-slice open-boundary path integral with slice observables
    `F : Fin (N + 1) → BoundedMeasurableObs (SpatialConfig S)`:
    `∫ U, (∏ t, F t (U t)) * (∏ t, K(U_t, U_{t+1})) ∂(pathHaar S (N + 1))`. -/
def openPathIntegral (S : SpatialSlice) (β : ℝ) (N : ℕ)
    (F : Fin (N + 1) → BoundedMeasurableObs (SpatialConfig S)) : ℝ :=
  ∫ U, (∏ t : Fin (N + 1), F t (U t)) * openPathWeight S β N U ∂(pathHaar S (N + 1))

/-- Iterated transfer-operator propagation of a sequence of slice observables
    `F_0, F_1, ..., F_N`:
    - `N = 0`: `F 0`
    - `N + 1`: `F 0 * T (iterObsPropagate (F ∘ Fin.succ))`. -/
def iterObsPropagate (S : SpatialSlice) (β : ℝ) :
    ∀ (N : ℕ), (Fin (N + 1) → BoundedMeasurableObs (SpatialConfig S)) →
      BoundedMeasurableObs (SpatialConfig S)
  | 0, F => F 0
  | N + 1, F => F 0 * transferOp S β (iterObsPropagate S β N (fun t => F t.succ))

lemma piFinSuccAbove_zero_symm_eq_cons {α : Type*} [MeasurableSpace α] {N : ℕ} (p : α × (Fin N → α)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => α) 0).symm p =
      Fin.cons (α := fun _ => α) p.1 p.2 := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

lemma openPathWeight_measurable (S : SpatialSlice) (β : ℝ) (N : ℕ) :
    Measurable (openPathWeight S β N) := by
  unfold openPathWeight
  exact Finset.measurable_prod Finset.univ fun t _ =>
    measurable_wilsonTransferKernel_comp S β (measurable_pi_apply t.castSucc) (measurable_pi_apply t.succ)

lemma openPathWeight_abs_le (S : SpatialSlice) (β : ℝ) (N : ℕ)
    (U : Fin (N + 1) → SpatialConfig S) :
    |openPathWeight S β N U| ≤ (kernelCMax S |β|) ^ N := by
  unfold openPathWeight
  rw [Finset.abs_prod]
  calc
    ∏ t : Fin N, |wilsonTransferKernel S β (U t.castSucc) (U t.succ)|
        ≤ ∏ _t : Fin N, kernelCMax S |β| :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun t _ => by
            rw [abs_of_pos (wilsonTransferKernel_pos S β _ _)]
            exact (wilsonTransferKernel_bounds_abs S β _ _).2
    _ = (kernelCMax S |β|) ^ N := by simp

lemma integrable_openPath_integrand (S : SpatialSlice) (β : ℝ) (N : ℕ)
    (F : Fin (N + 1) → BoundedMeasurableObs (SpatialConfig S)) :
    Integrable (fun U : Fin (N + 1) → SpatialConfig S =>
      (∏ t : Fin (N + 1), F t (U t)) * openPathWeight S β N U) (pathHaar S (N + 1)) := by
  have hmeas : Measurable (fun U : Fin (N + 1) → SpatialConfig S =>
      (∏ t : Fin (N + 1), F t (U t)) * openPathWeight S β N U) :=
    (Finset.measurable_prod Finset.univ fun t _ =>
      (F t).measurable'.comp (measurable_pi_apply t)).mul (openPathWeight_measurable S β N)
  have hbound : ∀ t : Fin (N + 1), ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |F t x| ≤ M :=
    fun t => (F t).nonneg_bound
  choose M hM0 hM using hbound
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    ((∏ t : Fin (N + 1), M t) * (kernelCMax S |β|) ^ N) (Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
  exact mul_le_mul
    (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun t _ => hM t (U t))
    (openPathWeight_abs_le S β N U)
    (abs_nonneg _)
    (Finset.prod_nonneg fun t _ => hM0 t)

/-- Conditional path integral over slices `1 .. N` given fixed slice-0 configuration `U₀`,
    proved equal to `(iterObsPropagate S β N F) U₀`. -/
lemma iterObsPropagate_eq_cond_pathIntegral (S : SpatialSlice) (β : ℝ) :
    ∀ (N : ℕ) (F : Fin (N + 1) → BoundedMeasurableObs (SpatialConfig S)) (U₀ : SpatialConfig S),
      iterObsPropagate S β N F U₀ =
        ∫ V : Fin N → SpatialConfig S,
          (∏ t : Fin (N + 1), F t (Fin.cons (α := fun _ => SpatialConfig S) U₀ V t)) *
            openPathWeight S β N (Fin.cons (α := fun _ => SpatialConfig S) U₀ V) ∂(pathHaar S N)
  | 0, F, U₀ => by
      have hconst : (fun V : Fin 0 → SpatialConfig S =>
          (∏ t : Fin 1, F t (Fin.cons (α := fun _ => SpatialConfig S) U₀ V t)) *
            openPathWeight S β 0 (Fin.cons (α := fun _ => SpatialConfig S) U₀ V)) =
          fun _ => F 0 U₀ := by
        funext V; simp [openPathWeight]
      rw [hconst, integral_const, probReal_univ, one_smul]
      rfl
  | N + 1, F, U₀ => by
      change F 0 U₀ * (∫ U₁, wilsonTransferKernel S β U₀ U₁ *
        iterObsPropagate S β N (fun t => F t.succ) U₁ ∂(sliceHaar S)) = _
      simp_rw [iterObsPropagate_eq_cond_pathIntegral S β N (fun t => F t.succ)]
      have hsplit : MeasurePreserving
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => SpatialConfig S) 0)
          (pathHaar S (N + 1)) ((sliceHaar S).prod (pathHaar S N)) := by
        unfold pathHaar
        exact measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => sliceHaar S) 0
      set g : (Fin (N + 1) → SpatialConfig S) → ℝ := fun V =>
        (∏ t : Fin (N + 2), F t (Fin.cons (α := fun _ => SpatialConfig S) U₀ V t)) *
          openPathWeight S β (N + 1) (Fin.cons (α := fun _ => SpatialConfig S) U₀ V)
      have hg_eq : ∀ p : SpatialConfig S × (Fin N → SpatialConfig S),
          g (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2) =
            F 0 U₀ * (wilsonTransferKernel S β U₀ p.1 *
              ((∏ t : Fin (N + 1), F t.succ (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2 t)) *
                openPathWeight S β N (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2))) := by
        rintro ⟨U₁, W⟩
        unfold g openPathWeight
        have hF : (∏ t : Fin (N + 2), F t (Fin.cons (α := fun _ => SpatialConfig S) U₀
            (Fin.cons (α := fun _ => SpatialConfig S) U₁ W) t)) =
          F 0 U₀ * ∏ t : Fin (N + 1), F t.succ (Fin.cons (α := fun _ => SpatialConfig S) U₁ W t) := by
          rw [Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
        have hW : (∏ t : Fin (N + 1), wilsonTransferKernel S β
            (Fin.cons (α := fun _ => SpatialConfig S) U₀ (Fin.cons (α := fun _ => SpatialConfig S) U₁ W) t.castSucc)
            (Fin.cons (α := fun _ => SpatialConfig S) U₀ (Fin.cons (α := fun _ => SpatialConfig S) U₁ W) t.succ)) =
          wilsonTransferKernel S β U₀ U₁ * ∏ t : Fin N, wilsonTransferKernel S β
            (Fin.cons (α := fun _ => SpatialConfig S) U₁ W t.castSucc)
            (Fin.cons (α := fun _ => SpatialConfig S) U₁ W t.succ) := by
          rw [Fin.prod_univ_succ]
          have h0 : (0 : Fin (N + 1)).castSucc = 0 := Fin.castSucc_zero
          have hs : ∀ t : Fin N, t.succ.castSucc = t.castSucc.succ := fun t => (Fin.castSucc_succ t).symm
          simp only [h0, hs, Fin.cons_zero, Fin.cons_succ]
        rw [hF, hW]
        ring
      have hg_int : Integrable (fun p : SpatialConfig S × (Fin N → SpatialConfig S) =>
          g (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2)) ((sliceHaar S).prod (pathHaar S N)) := by
        have hmeas : Measurable (fun p : SpatialConfig S × (Fin N → SpatialConfig S) =>
            g (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2)) := by
          have hcons : Measurable (fun p : SpatialConfig S × (Fin N → SpatialConfig S) =>
              Fin.cons (α := fun _ => SpatialConfig S) U₀ (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2)) := by
            rw [measurable_pi_iff]
            intro t
            refine Fin.cases ?_ (fun t' => ?_) t
            · simp only [Fin.cons_zero]; exact measurable_const
            · refine Fin.cases ?_ (fun t'' => ?_) t'
              · simp only [Fin.cons_succ, Fin.cons_zero]; exact measurable_fst
              · simp only [Fin.cons_succ]; exact (measurable_pi_apply t'').comp measurable_snd
          exact (Finset.measurable_prod Finset.univ fun t _ =>
            (F t).measurable'.comp ((measurable_pi_apply t).comp hcons)).mul
            ((openPathWeight_measurable S β (N + 1)).comp hcons)
        have hbound : ∀ t : Fin (N + 2), ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |F t x| ≤ M :=
          fun t => (F t).nonneg_bound
        choose M hM0 hM using hbound
        refine Integrable.of_bound hmeas.aestronglyMeasurable
          ((∏ t : Fin (N + 2), M t) * (kernelCMax S |β|) ^ (N + 1))
          (Eventually.of_forall fun p => ?_)
        rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
        exact mul_le_mul
          (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun t _ => hM t _)
          (openPathWeight_abs_le S β (N + 1) _)
          (abs_nonneg _)
          (Finset.prod_nonneg fun t _ => hM0 t)
      have hsymm := hsplit.symm
      have hmap : ∫ V, g V ∂(pathHaar S (N + 1)) =
          ∫ p, g (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2)
            ∂((sliceHaar S).prod (pathHaar S N)) := by
        have h := hsymm.integral_comp' (g := g)
        rw [← h]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        dsimp only
        rw [piFinSuccAbove_zero_symm_eq_cons]
      rw [hmap, integral_prod _ hg_int]
      have hfg : ∀ U₁, (∫ W, g (Fin.cons (α := fun _ => SpatialConfig S) U₁ W) ∂(pathHaar S N)) =
          F 0 U₀ * (wilsonTransferKernel S β U₀ U₁ *
            ∫ W, (∏ t : Fin (N + 1), F t.succ (Fin.cons (α := fun _ => SpatialConfig S) U₁ W t)) *
              openPathWeight S β N (Fin.cons (α := fun _ => SpatialConfig S) U₁ W) ∂(pathHaar S N)) := by
        intro U₁
        simp_rw [hg_eq (U₁, _), integral_const_mul]
      simp_rw [hfg, integral_const_mul]

/-- **Main Theorem 2a (Exact Open-Boundary `(N + 1)`-Slice Path-Integral Identification):**
    `openPathIntegral S β N F = ∫ U₀, (iterObsPropagate S β N F) U₀ ∂(sliceHaar S)`. -/
theorem openPathIntegral_eq_iter_transferOp (S : SpatialSlice) (β : ℝ) (N : ℕ)
    (F : Fin (N + 1) → BoundedMeasurableObs (SpatialConfig S)) :
    openPathIntegral S β N F = ∫ U₀, iterObsPropagate S β N F U₀ ∂(sliceHaar S) := by
  unfold openPathIntegral
  have hsplit : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => SpatialConfig S) 0)
      (pathHaar S (N + 1)) ((sliceHaar S).prod (pathHaar S N)) := by
    unfold pathHaar
    exact measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => sliceHaar S) 0
  have hmap := hsplit.symm.integral_comp'
    (g := fun U : Fin (N + 1) → SpatialConfig S =>
      (∏ t : Fin (N + 1), F t (U t)) * openPathWeight S β N U)
  have hfun_eq : (fun p : SpatialConfig S × (Fin N → SpatialConfig S) =>
      ((fun U : Fin (N + 1) → SpatialConfig S =>
        (∏ t : Fin (N + 1), F t (U t)) * openPathWeight S β N U) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => SpatialConfig S) 0).symm) p) =
      fun p => (∏ t : Fin (N + 1), F t (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2 t)) *
        openPathWeight S β N (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2) := by
    funext p; simp only [Function.comp_apply, piFinSuccAbove_zero_symm_eq_cons]
  have hint_prod : Integrable (fun p : SpatialConfig S × (Fin N → SpatialConfig S) =>
      (∏ t : Fin (N + 1), F t (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2 t)) *
        openPathWeight S β N (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2))
      ((sliceHaar S).prod (pathHaar S N)) := by
    rw [← hfun_eq]
    exact hsplit.symm.integrable_comp_of_integrable (integrable_openPath_integrand S β N F)
  have heq : (∫ U, (∏ t : Fin (N + 1), F t (U t)) * openPathWeight S β N U ∂(pathHaar S (N + 1))) =
      ∫ p : SpatialConfig S × (Fin N → SpatialConfig S),
        (∏ t : Fin (N + 1), F t (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2 t)) *
          openPathWeight S β N (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2)
        ∂((sliceHaar S).prod (pathHaar S N)) := by
    rw [← hmap]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [piFinSuccAbove_zero_symm_eq_cons]
  rw [heq, integral_prod _ hint_prod]
  refine integral_congr_ae (Eventually.of_forall fun U₀ => ?_)
  exact (iterObsPropagate_eq_cond_pathIntegral S β N F U₀).symm

/-- **Open-Boundary Correlator with Boundary Vectors `φ_L, φ_R`:**
    For `N ≥ 1`, inserting `φ_L * F_0` at `t = 0`, `1` at intermediate times, and `φ_R` at `t = N`
    reproduces `⟨φ_L, F_0 * T^N φ_R⟩_{L²(sliceHaar S)}`. -/
theorem openBoundaryTwoPoint_eq_pathIntegral (S : SpatialSlice) (β : ℝ) (N : ℕ)
    (φ_L φ_R : BoundedMeasurableObs (SpatialConfig S)) :
    l2Inner (sliceHaar S) φ_L (((transferOp S β) ^ N) φ_R) =
      openPathIntegral S β N (fun t =>
        if t.1 = 0 then (if N = 0 then φ_L * φ_R else φ_L)
        else if t.1 = N then φ_R else 1) := by
  rw [openPathIntegral_eq_iter_transferOp]
  induction N generalizing φ_L with
  | zero =>
      simp [iterObsPropagate, l2Inner]
  | succ k ih =>
      have hsucc :
          iterObsPropagate S β (k + 1)
            (fun t => if t.1 = 0 then (if k + 1 = 0 then φ_L * φ_R else φ_L)
              else if t.1 = k + 1 then φ_R else 1) =
          φ_L * transferOp S β (((transferOp S β) ^ k) φ_R) := by
        have hstep : ∀ m : ℕ,
            iterObsPropagate S β m (fun t : Fin (m + 1) => if t.1 = m then φ_R else 1) =
              ((transferOp S β) ^ m) φ_R := by
          intro m
          induction m with
          | zero => simp [iterObsPropagate]
          | succ r ihr =>
              change (if (0 : Fin (r + 2)).1 = r + 1 then φ_R else 1) *
                transferOp S β (iterObsPropagate S β r (fun t : Fin (r + 1) =>
                  if t.succ.1 = r + 1 then φ_R else 1)) = _
              have hfun1 : (fun t : Fin (r + 1) => if t.succ.1 = r + 1 then φ_R else 1) =
                  (fun t : Fin (r + 1) => if t.1 = r then φ_R else 1) := by
                funext t; simp [Fin.val_succ]
              rw [hfun1, ihr]
              have hne : (0 : Fin (r + 2)).1 ≠ r + 1 := by simp
              rw [if_neg hne, pow_succ']
              ext U; exact one_mul _
        change (if (0 : Fin (k + 2)).1 = 0 then (if k + 1 = 0 then φ_L * φ_R else φ_L)
            else if (0 : Fin (k + 2)).1 = k + 1 then φ_R else 1) *
          transferOp S β (iterObsPropagate S β k (fun t : Fin (k + 1) =>
            if t.succ.1 = 0 then (if k + 1 = 0 then φ_L * φ_R else φ_L)
            else if t.succ.1 = k + 1 then φ_R else 1)) = _
        have hfun : (fun t : Fin (k + 1) =>
            if t.succ.1 = 0 then (if k + 1 = 0 then φ_L * φ_R else φ_L)
            else if t.succ.1 = k + 1 then φ_R else 1) =
            (fun t : Fin (k + 1) => if t.1 = k then φ_R else 1) := by
          funext t
          simp [Fin.val_succ]
        rw [hfun, hstep k]
        simp
      rw [hsucc, pow_succ']
      rfl

-- ----------------------------------------------------------------------------
-- Periodic Time Boundaries (`N ≥ 1` slices): Kernel Trace `Tr(T^N)` & 2-Point
-- ----------------------------------------------------------------------------

/-- Iterated integral kernel `K^{(n)}(U, V)` for `n ≥ 1` (with `n = 0` dummy `0`):
    - `iterKernel S β 1 U V = K(U, V)`
    - `iterKernel S β (n + 2) U V = ∫ W, K(U, W) * iterKernel S β (n + 1) W V ∂(sliceHaar S)`. -/
def iterKernel (S : SpatialSlice) (β : ℝ) :
    ℕ → SpatialConfig S → SpatialConfig S → ℝ
  | 0, _, _ => 0
  | 1, U, V => wilsonTransferKernel S β U V
  | n + 2, U, V => ∫ W, wilsonTransferKernel S β U W * iterKernel S β (n + 1) W V ∂(sliceHaar S)

/-- Explicit two-sided bounds and measurability of `iterKernel S β n` for all `n ≥ 1`:
    `(c_min S |β|)^n ≤ iterKernel S β n U V ≤ (c_max S |β|)^n`. -/
lemma iterKernel_bounds_and_meas (S : SpatialSlice) (β : ℝ) :
    ∀ n : ℕ, 1 ≤ n →
      Measurable (Function.uncurry (iterKernel S β n)) ∧
      ∀ U V, (kernelCMin S |β|) ^ n ≤ iterKernel S β n U V ∧
        iterKernel S β n U V ≤ (kernelCMax S |β|) ^ n
  | 0, h => by omega
  | 1, _ =>
      ⟨measurable_wilsonTransferKernel S β, fun U V => by
        simpa [iterKernel] using wilsonTransferKernel_bounds_abs S β U V⟩
  | n + 2, _ => by
      rcases iterKernel_bounds_and_meas S β (n + 1) (by omega) with ⟨hmeas, hbd⟩
      have hprod_meas : Measurable (fun p : (SpatialConfig S × SpatialConfig S) × SpatialConfig S =>
          wilsonTransferKernel S β p.1.1 p.2 * iterKernel S β (n + 1) p.2 p.1.2) :=
        ((measurable_wilsonTransferKernel S β).comp
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
          (hmeas.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
      refine ⟨hprod_meas.stronglyMeasurable.integral_prod_right'.measurable, fun U V => ?_⟩
      have hint : Integrable (fun W => wilsonTransferKernel S β U W * iterKernel S β (n + 1) W V)
          (sliceHaar S) := by
        have hm : Measurable (fun W => wilsonTransferKernel S β U W * iterKernel S β (n + 1) W V) :=
          ((measurable_wilsonTransferKernel S β).comp
              (measurable_const.prodMk measurable_id)).mul
            (hmeas.comp (measurable_id.prodMk measurable_const))
        refine Integrable.of_bound hm.aestronglyMeasurable
          (kernelCMax S |β| * (kernelCMax S |β|) ^ (n + 1)) (Eventually.of_forall fun W => ?_)
        have hposW : 0 < iterKernel S β (n + 1) W V :=
          lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) _) (hbd W V).1
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonTransferKernel_pos S β U W),
          abs_of_pos hposW]
        exact mul_le_mul (wilsonTransferKernel_bounds_abs S β U W).2 (hbd W V).2
          hposW.le (kernelCMax_pos S |β|).le
      constructor
      · calc
          (kernelCMin S |β|) ^ (n + 2)
              = ∫ _W, (kernelCMin S |β| * (kernelCMin S |β|) ^ (n + 1)) ∂(sliceHaar S) := by
                rw [integral_const, probReal_univ, one_smul]; ring
          _ ≤ iterKernel S β (n + 2) U V :=
                integral_mono (integrable_const _) hint fun W =>
                  mul_le_mul (wilsonTransferKernel_bounds_abs S β U W).1 (hbd W V).1
                    (pow_nonneg (kernelCMin_pos S |β|).le _)
                    (wilsonTransferKernel_pos S β U W).le
      · calc
          iterKernel S β (n + 2) U V
              ≤ ∫ _W, (kernelCMax S |β| * (kernelCMax S |β|) ^ (n + 1)) ∂(sliceHaar S) :=
                integral_mono hint (integrable_const _) fun W =>
                  mul_le_mul (wilsonTransferKernel_bounds_abs S β U W).2 (hbd W V).2
                    (lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) _) (hbd W V).1).le
                    (kernelCMax_pos S |β|).le
          _ = (kernelCMax S |β|) ^ (n + 2) := by
                rw [integral_const, probReal_univ, one_smul]; ring

/-- **Exact Iterated Kernel Representation of `T^n` (`n ≥ 1`):**
    `((transferOp S β) ^ n) f U = ∫ V, iterKernel S β n U V * f V ∂(sliceHaar S)`. -/
theorem transferOp_pow_eq_iterKernel (S : SpatialSlice) (β : ℝ) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (f : BoundedMeasurableObs (SpatialConfig S)) (U : SpatialConfig S),
      (((transferOp S β) ^ n) f) U =
        ∫ V, iterKernel S β n U V * f V ∂(sliceHaar S)
  | 0, h => by omega
  | 1, _ => fun f U => by simp [iterKernel, transferOp_apply]
  | n + 2, _ => fun f U => by
      have ih := transferOp_pow_eq_iterKernel S β (n + 1) (by omega) f
      rw [pow_succ']
      change ∫ W, wilsonTransferKernel S β U W * (((transferOp S β) ^ (n + 1)) f W) ∂(sliceHaar S) = _
      simp_rw [ih]
      rcases iterKernel_bounds_and_meas S β (n + 1) (by omega) with ⟨hmeas, hbd⟩
      rcases f.nonneg_bound with ⟨Mf, _, hMf⟩
      have hprod_int : Integrable (fun p : SpatialConfig S × SpatialConfig S =>
          wilsonTransferKernel S β U p.1 * (iterKernel S β (n + 1) p.1 p.2 * f p.2))
          ((sliceHaar S).prod (sliceHaar S)) := by
        have hm : Measurable (fun p : SpatialConfig S × SpatialConfig S =>
            wilsonTransferKernel S β U p.1 * (iterKernel S β (n + 1) p.1 p.2 * f p.2)) :=
          (((measurable_wilsonTransferKernel S β).comp
              (measurable_const.prodMk measurable_id)).comp measurable_fst).mul
            (hmeas.mul (f.measurable'.comp measurable_snd))
        refine Integrable.of_bound hm.aestronglyMeasurable
          (kernelCMax S |β| * ((kernelCMax S |β|) ^ (n + 1) * Mf))
          (Eventually.of_forall fun p => ?_)
        have hpos : 0 < iterKernel S β (n + 1) p.1 p.2 :=
          lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) _) (hbd p.1 p.2).1
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (wilsonTransferKernel_pos S β U p.1),
          abs_of_pos hpos]
        exact mul_le_mul (wilsonTransferKernel_bounds_abs S β U p.1).2
          (mul_le_mul (hbd p.1 p.2).2 (hMf p.2) (abs_nonneg _) (pow_nonneg (kernelCMax_pos S |β|).le _))
          (mul_nonneg hpos.le (abs_nonneg _)) (kernelCMax_pos S |β|).le
      have h1 : (∫ W, wilsonTransferKernel S β U W *
          (∫ V, iterKernel S β (n + 1) W V * f V ∂(sliceHaar S)) ∂(sliceHaar S)) =
          ∫ W, (∫ V, wilsonTransferKernel S β U W *
            (iterKernel S β (n + 1) W V * f V) ∂(sliceHaar S)) ∂(sliceHaar S) :=
        integral_congr_ae (Eventually.of_forall fun W => (integral_const_mul _ _).symm)
      rw [h1, integral_integral_swap hprod_int]
      refine integral_congr_ae (Eventually.of_forall fun V => ?_)
      dsimp only
      have h2 : (fun W => wilsonTransferKernel S β U W * (iterKernel S β (n + 1) W V * f V)) =
          fun W => (wilsonTransferKernel S β U W * iterKernel S β (n + 1) W V) * f V := by
        funext W; ring
      rw [h2, integral_mul_const]
      rfl

/-- Exact Chapman–Kolmogorov semigroup identity for `iterKernel`:
    `iterKernel S β (a + b) U V = ∫ W, iterKernel S β a U W * iterKernel S β b W V ∂(sliceHaar S)`. -/
theorem iterKernel_add (S : SpatialSlice) (β : ℝ) :
    ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b → ∀ U V,
      iterKernel S β (a + b) U V =
        ∫ W, iterKernel S β a U W * iterKernel S β b W V ∂(sliceHaar S)
  | 0, _, ha, _ => by omega
  | 1, b, _, hb => fun U V => by
      cases b with
      | zero => omega
      | succ k =>
        rw [show 1 + (k + 1) = k + 2 by omega]
        rfl
  | a + 2, b, _, hb => fun U V => by
      have ih := iterKernel_add S β (a + 1) b (by omega) hb
      have hstep : a + 2 + b = (a + 1 + b) + 1 := by omega
      rw [hstep]
      have hpos_ab : 1 ≤ a + 1 + b := by omega
      cases hEq : a + 1 + b with
      | zero => omega
      | succ m =>
        change ∫ X, wilsonTransferKernel S β U X * iterKernel S β (m + 1) X V ∂(sliceHaar S) = _
        rw [← hEq]
        simp_rw [ih]
        rcases iterKernel_bounds_and_meas S β (a + 1) (by omega) with ⟨hmeasA, hbdA⟩
        rcases iterKernel_bounds_and_meas S β b hb with ⟨hmeasB, hbdB⟩
        have hprod_int : Integrable (fun p : SpatialConfig S × SpatialConfig S =>
            wilsonTransferKernel S β U p.1 * (iterKernel S β (a + 1) p.1 p.2 * iterKernel S β b p.2 V))
            ((sliceHaar S).prod (sliceHaar S)) := by
          have hm : Measurable (fun p : SpatialConfig S × SpatialConfig S =>
              wilsonTransferKernel S β U p.1 * (iterKernel S β (a + 1) p.1 p.2 * iterKernel S β b p.2 V)) :=
            (((measurable_wilsonTransferKernel S β).comp
                (measurable_const.prodMk measurable_id)).comp measurable_fst).mul
              (hmeasA.mul (hmeasB.comp (measurable_snd.prodMk measurable_const)))
          refine Integrable.of_bound hm.aestronglyMeasurable
            (kernelCMax S |β| * ((kernelCMax S |β|) ^ (a + 1) * (kernelCMax S |β|) ^ b))
            (Eventually.of_forall fun p => ?_)
          have hpA : 0 < iterKernel S β (a + 1) p.1 p.2 :=
            lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) _) (hbdA p.1 p.2).1
          have hpB : 0 < iterKernel S β b p.2 V :=
            lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) _) (hbdB p.2 V).1
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (wilsonTransferKernel_pos S β U p.1),
            abs_of_pos hpA, abs_of_pos hpB]
          exact mul_le_mul (wilsonTransferKernel_bounds_abs S β U p.1).2
            (mul_le_mul (hbdA p.1 p.2).2 (hbdB p.2 V).2 hpB.le (pow_nonneg (kernelCMax_pos S |β|).le _))
            (mul_nonneg hpA.le hpB.le) (kernelCMax_pos S |β|).le
        have h1 : (∫ X, wilsonTransferKernel S β U X *
            (∫ W, iterKernel S β (a + 1) X W * iterKernel S β b W V ∂(sliceHaar S)) ∂(sliceHaar S)) =
            ∫ X, (∫ W, wilsonTransferKernel S β U X *
              (iterKernel S β (a + 1) X W * iterKernel S β b W V) ∂(sliceHaar S)) ∂(sliceHaar S) :=
          integral_congr_ae (Eventually.of_forall fun X => (integral_const_mul _ _).symm)
        rw [h1, integral_integral_swap hprod_int]
        refine integral_congr_ae (Eventually.of_forall fun W => ?_)
        dsimp only
        have h2 : (fun X => wilsonTransferKernel S β U X *
            (iterKernel S β (a + 1) X W * iterKernel S β b W V)) =
            fun X => (wilsonTransferKernel S β U X * iterKernel S β (a + 1) X W) *
              iterKernel S β b W V := by
          funext X; ring
        rw [h2, integral_mul_const]
        rfl

/-- Periodic-time (`N` slices, `N ≥ 1`) Boltzmann weight
    `∏_{t : Fin N} K(U_t, U_{(t + 1) mod N})`. -/
def periodicPathWeight (S : SpatialSlice) (β : ℝ) (N : ℕ) [NeZero N]
    (U : Fin N → SpatialConfig S) : ℝ :=
  ∏ t : Fin N, wilsonTransferKernel S β (U t) (U ⟨(t.1 + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩)

/-- Exact periodic-time partition function `Z_periodic(N) = ∫ ∏ K(U_t, U_{t+1 mod N}) dμ^N`. -/
def Z_periodic (S : SpatialSlice) (β : ℝ) (N : ℕ) [NeZero N] : ℝ :=
  ∫ U, periodicPathWeight S β N U ∂(pathHaar S N)

/-- Kernel trace `Tr(T^N) = ∫ U, K^{(N)}(U, U) ∂μ`. -/
def kernelTrace (S : SpatialSlice) (β : ℝ) (N : ℕ) : ℝ :=
  ∫ U, iterKernel S β N U U ∂(sliceHaar S)

/-- Helper: integrating out `k` intermediate slices between endpoints `U₀` and `U_end`
    produces `iterKernel S β (k + 1) U₀ U_end`. -/
lemma pathIntegral_chain_eq_iterKernel (S : SpatialSlice) (β : ℝ) :
    ∀ (k : ℕ) (U₀ U_end : SpatialConfig S),
      (∫ W : Fin k → SpatialConfig S,
        (openPathWeight S β k (Fin.cons (α := fun _ => SpatialConfig S) U₀ W)) *
          wilsonTransferKernel S β (Fin.cons (α := fun _ => SpatialConfig S) U₀ W (Fin.last k)) U_end
        ∂(pathHaar S k)) =
      iterKernel S β (k + 1) U₀ U_end
  | 0, U₀, U_end => by
      have hconst : (fun W : Fin 0 → SpatialConfig S =>
          openPathWeight S β 0 (Fin.cons (α := fun _ => SpatialConfig S) U₀ W) *
            wilsonTransferKernel S β (Fin.cons (α := fun _ => SpatialConfig S) U₀ W (Fin.last 0)) U_end) =
          fun _ => wilsonTransferKernel S β U₀ U_end := by
        funext W; simp [openPathWeight]
      rw [hconst, integral_const, probReal_univ, one_smul]
      rfl
  | k + 1, U₀, U_end => by
      have hsplit : MeasurePreserving
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => SpatialConfig S) 0)
          (pathHaar S (k + 1)) ((sliceHaar S).prod (pathHaar S k)) := by
        unfold pathHaar
        exact measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => sliceHaar S) 0
      set g : (Fin (k + 1) → SpatialConfig S) → ℝ := fun W =>
        openPathWeight S β (k + 1) (Fin.cons (α := fun _ => SpatialConfig S) U₀ W) *
          wilsonTransferKernel S β (Fin.cons (α := fun _ => SpatialConfig S) U₀ W (Fin.last (k + 1))) U_end
      have hg_eq : ∀ p : SpatialConfig S × (Fin k → SpatialConfig S),
          g (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2) =
            wilsonTransferKernel S β U₀ p.1 *
              (openPathWeight S β k (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2) *
                wilsonTransferKernel S β (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2 (Fin.last k)) U_end) := by
        rintro ⟨U₁, V⟩
        unfold g openPathWeight
        rw [Fin.prod_univ_succ]
        have h0 : (0 : Fin (k + 1)).castSucc = 0 := Fin.castSucc_zero
        have hs : ∀ t : Fin k, t.succ.castSucc = t.castSucc.succ := fun t => (Fin.castSucc_succ t).symm
        have hlast : (Fin.last (k + 1) : Fin (k + 2)) = (Fin.last k).succ := rfl
        simp only [h0, hs, hlast, Fin.cons_zero, Fin.cons_succ]
        ring
      have hg_int : Integrable (fun p : SpatialConfig S × (Fin k → SpatialConfig S) =>
          g (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2)) ((sliceHaar S).prod (pathHaar S k)) := by
        have hcons : Measurable (fun p : SpatialConfig S × (Fin k → SpatialConfig S) =>
            Fin.cons (α := fun _ => SpatialConfig S) U₀ (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2)) := by
          rw [measurable_pi_iff]
          intro t
          refine Fin.cases ?_ (fun t' => ?_) t
          · simp only [Fin.cons_zero]; exact measurable_const
          · refine Fin.cases ?_ (fun t'' => ?_) t'
            · simp only [Fin.cons_succ, Fin.cons_zero]; exact measurable_fst
            · simp only [Fin.cons_succ]; exact (measurable_pi_apply t'').comp measurable_snd
        have hm : Measurable (fun p : SpatialConfig S × (Fin k → SpatialConfig S) =>
            g (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2)) :=
          ((openPathWeight_measurable S β (k + 1)).comp hcons).mul
            (measurable_wilsonTransferKernel_comp S β
              ((measurable_pi_apply (Fin.last (k + 1))).comp hcons) measurable_const)
        refine Integrable.of_bound hm.aestronglyMeasurable
          ((kernelCMax S |β|) ^ (k + 1) * kernelCMax S |β|) (Eventually.of_forall fun p => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonTransferKernel_pos S β _ _)]
        exact mul_le_mul (openPathWeight_abs_le S β (k + 1) _)
          (wilsonTransferKernel_bounds_abs S β _ _).2
          (wilsonTransferKernel_pos S β _ _).le (pow_nonneg (kernelCMax_pos S |β|).le _)
      have hmap : ∫ W, g W ∂(pathHaar S (k + 1)) =
          ∫ p : SpatialConfig S × (Fin k → SpatialConfig S),
            g (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2)
            ∂((sliceHaar S).prod (pathHaar S k)) := by
        rw [← hsplit.symm.integral_comp' (g := g)]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        dsimp only
        rw [piFinSuccAbove_zero_symm_eq_cons]
      rw [hmap, integral_prod _ hg_int]
      change ∫ U₁, (∫ V, g (Fin.cons (α := fun _ => SpatialConfig S) U₁ V) ∂(pathHaar S k)) ∂(sliceHaar S) =
        ∫ U₁, wilsonTransferKernel S β U₀ U₁ * iterKernel S β (k + 1) U₁ U_end ∂(sliceHaar S)
      refine integral_congr_ae (Eventually.of_forall fun U₁ => ?_)
      simp_rw [hg_eq (U₁, _)]
      rw [integral_const_mul, pathIntegral_chain_eq_iterKernel S β k U₁ U_end]

/-- **Main Theorem 2b (Exact Periodic Partition Function = Kernel Trace `Tr(T^N)`):**
    For every `N ≥ 1`, `Z_periodic S β N = ∫ U, iterKernel S β N U U ∂(sliceHaar S) > 0`. -/
theorem Z_periodic_eq_kernelTrace (S : SpatialSlice) (β : ℝ) (N : ℕ) [NeZero N] :
    Z_periodic S β N = kernelTrace S β N ∧ 0 < Z_periodic S β N := by
  have hNpos : 0 < N := NeZero.pos N
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  have hsplit : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => SpatialConfig S) 0)
      (pathHaar S (k + 1)) ((sliceHaar S).prod (pathHaar S k)) := by
    unfold pathHaar
    exact measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => sliceHaar S) 0
  have hwt : ∀ (U₀ : SpatialConfig S) (W : Fin k → SpatialConfig S),
      periodicPathWeight S β (k + 1) (Fin.cons (α := fun _ => SpatialConfig S) U₀ W) =
        openPathWeight S β k (Fin.cons (α := fun _ => SpatialConfig S) U₀ W) *
          wilsonTransferKernel S β (Fin.cons (α := fun _ => SpatialConfig S) U₀ W (Fin.last k)) U₀ := by
    intro U₀ W
    unfold periodicPathWeight openPathWeight
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun t _ => ?_
      have ht := t.2
      have hmod : (t.castSucc.1 + 1) % (k + 1) = t.succ.1 :=
        Nat.mod_eq_of_lt (by simp [Fin.val_castSucc])
      have hfin : (⟨(t.castSucc.1 + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = t.succ :=
        Fin.ext hmod
      rw [hfin]
    · have hmod : ((Fin.last k).1 + 1) % (k + 1) = 0 := by simp
      have hfin : (⟨((Fin.last k).1 + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = 0 :=
        Fin.ext hmod
      rw [hfin, Fin.cons_zero]
  have hint : Integrable (fun p : SpatialConfig S × (Fin k → SpatialConfig S) =>
      periodicPathWeight S β (k + 1) (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2))
      ((sliceHaar S).prod (pathHaar S k)) := by
    have hcons : Measurable (fun p : SpatialConfig S × (Fin k → SpatialConfig S) =>
        Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2) := by
      have heq : (fun p : SpatialConfig S × (Fin k → SpatialConfig S) =>
          Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2) =
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => SpatialConfig S) 0).symm := by
        funext p; exact (piFinSuccAbove_zero_symm_eq_cons p).symm
      rw [heq]
      exact (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => SpatialConfig S) 0).symm.measurable
    have hm : Measurable (fun p : SpatialConfig S × (Fin k → SpatialConfig S) =>
        periodicPathWeight S β (k + 1) (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2)) := by
      unfold periodicPathWeight
      exact Finset.measurable_prod Finset.univ fun t _ =>
        measurable_wilsonTransferKernel_comp S β
          ((measurable_pi_apply t).comp hcons) ((measurable_pi_apply _).comp hcons)
    refine Integrable.of_bound hm.aestronglyMeasurable ((kernelCMax S |β|) ^ (k + 1))
      (Eventually.of_forall fun p => ?_)
    unfold periodicPathWeight
    rw [Real.norm_eq_abs, Finset.abs_prod]
    calc
      ∏ t : Fin (k + 1), |wilsonTransferKernel S β _ _|
          ≤ ∏ _t : Fin (k + 1), kernelCMax S |β| :=
            Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun t _ => by
              rw [abs_of_pos (wilsonTransferKernel_pos S β _ _)]
              exact (wilsonTransferKernel_bounds_abs S β _ _).2
      _ = (kernelCMax S |β|) ^ (k + 1) := by simp
  have hZ_eq : Z_periodic S β (k + 1) = kernelTrace S β (k + 1) := by
    unfold Z_periodic kernelTrace
    have hmap : ∫ U, periodicPathWeight S β (k + 1) U ∂(pathHaar S (k + 1)) =
        ∫ p : SpatialConfig S × (Fin k → SpatialConfig S),
          periodicPathWeight S β (k + 1) (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2)
          ∂((sliceHaar S).prod (pathHaar S k)) := by
      rw [← hsplit.symm.integral_comp']
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only
      rw [piFinSuccAbove_zero_symm_eq_cons]
    rw [hmap, integral_prod _ hint]
    refine integral_congr_ae (Eventually.of_forall fun U₀ => ?_)
    simp_rw [hwt U₀]
    exact pathIntegral_chain_eq_iterKernel S β k U₀ U₀
  refine ⟨hZ_eq, ?_⟩
  rw [hZ_eq]
  unfold kernelTrace
  rcases iterKernel_bounds_and_meas S β (k + 1) (by omega) with ⟨hmeas, hbd⟩
  have hint_diag : Integrable (fun U => iterKernel S β (k + 1) U U) (sliceHaar S) := by
    refine Integrable.of_bound (hmeas.comp (measurable_id.prodMk measurable_id)).aestronglyMeasurable
      ((kernelCMax S |β|) ^ (k + 1)) (Eventually.of_forall fun U => ?_)
    have hp := lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) _) (hbd U U).1
    rw [Real.norm_eq_abs, abs_of_pos hp]
    exact (hbd U U).2
  have hle : (kernelCMin S |β|) ^ (k + 1) ≤ ∫ U, iterKernel S β (k + 1) U U ∂(sliceHaar S) := by
    calc
      (kernelCMin S |β|) ^ (k + 1)
          = ∫ _U, (kernelCMin S |β|) ^ (k + 1) ∂(sliceHaar S) := by
            rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ U, iterKernel S β (k + 1) U U ∂(sliceHaar S) :=
            integral_mono (integrable_const _) hint_diag fun U => (hbd U U).1
  exact lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) _) hle

/-- Exact periodic two-point correlator `⟨F(0) G(t)⟩_per` for `1 ≤ t < N` using the
    cyclic kernel trace `Tr(M_F T^t M_G T^{N-t}) / Tr(T^N)`. -/
def periodicTwoPointTrace (S : SpatialSlice) (β : ℝ) (N t : ℕ)
    (F G : BoundedMeasurableObs (SpatialConfig S)) : ℝ :=
  (∫ U, (∫ V, F U * iterKernel S β t U V * G V * iterKernel S β (N - t) V U
    ∂(sliceHaar S)) ∂(sliceHaar S)) / kernelTrace S β N

/-- Exact periodic two-point path-integral correlator on `N = t + s` slices (`t ≥ 1, s ≥ 1`),
    with `F` at slice `0` and `G` at slice `t`. -/
def periodicTwoPointPath (S : SpatialSlice) (β : ℝ) (t s : ℕ) [NeZero (t + s)]
    (ht : t < t + s) (F G : BoundedMeasurableObs (SpatialConfig S)) : ℝ :=
  (∫ U : Fin (t + s) → SpatialConfig S,
    F (U ⟨0, NeZero.pos (t + s)⟩) * G (U ⟨t, ht⟩) *
      periodicPathWeight S β (t + s) U ∂(pathHaar S (t + s))) /
  Z_periodic S β (t + s)

/-- **Main Theorem 2c (Exact Periodic Two-Point Correlator = `Tr(M_F T^t M_G T^{N-t}) / Tr(T^N)`):**
    For `t ≥ 1` and `s ≥ 1` (`N = t + s`), the periodic two-point path integral equals
    the cyclic kernel trace `periodicTwoPointTrace S β (t + s) t F G`! -/
theorem periodicTwoPoint_eq_kernelTrace (S : SpatialSlice) (β : ℝ)
    (t s : ℕ) (ht1 : 1 ≤ t) (hs1 : 1 ≤ s) :
    haveI : NeZero (t + s) := ⟨by omega⟩
    ∀ (F G : BoundedMeasurableObs (SpatialConfig S)),
      periodicTwoPointPath S β t s (by omega) F G =
        periodicTwoPointTrace S β (t + s) t F G := by
  haveI : NeZero (t + s) := ⟨by omega⟩
  intro F G
  unfold periodicTwoPointPath periodicTwoPointTrace
  rw [(Z_periodic_eq_kernelTrace S β (t + s)).1]
  have hsub : t + s - t = s := by omega
  rw [hsub]
  congr 1
  -- Decompose `Fin (t + s) → SpatialConfig S` into `(U₀, W₁ : Fin (t-1) → Σ, U_t, W₂ : Fin (s-1) → Σ)`
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  -- Explicit measurable equivalence splitting `Fin ((a + 1) + (b + 1))` into
  -- `(U₀, U_t) × (W₁ : Fin a → Σ) × (W₂ : Fin b → Σ)`
  let splitEquiv :
      (Fin ((a + 1) + (b + 1)) → SpatialConfig S) ≃ᵐ
        (SpatialConfig S × SpatialConfig S) × ((Fin a → SpatialConfig S) × (Fin b → SpatialConfig S)) :=
    { toFun := fun U =>
        ((U ⟨0, by omega⟩, U ⟨a + 1, by omega⟩),
          (fun i : Fin a => U ⟨i.1 + 1, by omega⟩,
           fun j : Fin b => U ⟨a + 2 + j.1, by omega⟩))
      invFun := fun p idx =>
        if h0 : idx.1 = 0 then p.1.1
        else if h1 : idx.1 < a + 1 then p.2.1 ⟨idx.1 - 1, by omega⟩
        else if h2 : idx.1 = a + 1 then p.1.2
        else p.2.2 ⟨idx.1 - (a + 2), by omega⟩
      left_inv := fun U => by
        funext idx
        have hidx := idx.2
        by_cases h0 : idx.1 = 0
        · simp [h0]; congr 1; exact Fin.ext h0.symm
        · by_cases h1 : idx.1 < a + 1
          · simp only [h0, h1, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
          · by_cases h2 : idx.1 = a + 1
            · simp [h2]; congr 1; exact Fin.ext h2.symm
            · simp only [h0, h1, h2, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun ⟨⟨U₀, U_t⟩, ⟨W₁, W₂⟩⟩ => by
        refine Prod.ext (Prod.ext (by simp) (by simp)) (Prod.ext ?_ ?_)
        · funext i
          have hi := i.2
          have h2 : i.1 + 1 < a + 1 := by omega
          simp [h2]
        · funext j
          have hj := j.2
          have h2 : ¬ (a + 2 + j.1 < a + 1) := by omega
          have h3 : a + 2 + j.1 ≠ a + 1 := by omega
          simp [h2, h3]
      measurable_toFun := by
        refine (((measurable_pi_apply _).prodMk (measurable_pi_apply _)).prodMk ?_)
        refine (measurable_pi_iff.mpr fun i => measurable_pi_apply _).prodMk
          (measurable_pi_iff.mpr fun j => measurable_pi_apply _)
      measurable_invFun := by
        rw [measurable_pi_iff]
        intro idx
        by_cases h0 : idx.1 = 0
        · convert measurable_fst.comp measurable_fst using 1
          funext p; exact dif_pos h0
        · by_cases h1 : idx.1 < a + 1
          · convert (measurable_pi_apply (⟨idx.1 - 1, by omega⟩ : Fin a)).comp
              (measurable_fst.comp measurable_snd) using 1
            funext p; exact (dif_neg h0).trans (dif_pos h1)
          · by_cases h2 : idx.1 = a + 1
            · convert measurable_snd.comp measurable_fst using 1
              funext p; exact (dif_neg h0).trans ((dif_neg h1).trans (dif_pos h2))
            · convert (measurable_pi_apply (⟨idx.1 - (a + 2), by have := idx.2; omega⟩ : Fin b)).comp
                (measurable_snd.comp measurable_snd) using 1
              funext p; exact (dif_neg h0).trans ((dif_neg h1).trans (dif_neg h2)) }
  -- Prove `splitEquiv` is measure-preserving by factoring through `piEquivPiSubtypeProd`, `piFinSuccAbove`, `prodAssoc`, `prodComm`
  have hmp_split : MeasurePreserving splitEquiv (pathHaar S ((a + 1) + (b + 1)))
      (((sliceHaar S).prod (sliceHaar S)).prod ((pathHaar S a).prod (pathHaar S b))) := by
    let eqL : {i : Fin ((a + 1) + (b + 1)) // i.1 < a + 1} ≃ Fin (a + 1) :=
      { toFun := fun ⟨i, hi⟩ => ⟨i.1, hi⟩
        invFun := fun i => ⟨⟨i.1, by omega⟩, i.2⟩
        left_inv := fun ⟨i, hi⟩ => by apply Subtype.ext; apply Fin.ext; rfl
        right_inv := fun i => by apply Fin.ext; rfl }
    let eqR : {i : Fin ((a + 1) + (b + 1)) // ¬ i.1 < a + 1} ≃ Fin (b + 1) :=
      { toFun := fun ⟨i, hi⟩ => ⟨i.1 - (a + 1), by have := i.2; omega⟩
        invFun := fun j => ⟨⟨a + 1 + j.1, by have := j.2; omega⟩, by dsimp; omega⟩
        left_inv := fun ⟨i, hi⟩ => by apply Subtype.ext; apply Fin.ext; dsimp; omega
        right_inv := fun j => by apply Fin.ext; dsimp; omega }
    let e1 : (Fin ((a + 1) + (b + 1)) → SpatialConfig S) ≃ᵐ
        (Fin (a + 1) → SpatialConfig S) × (Fin (b + 1) → SpatialConfig S) :=
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => SpatialConfig S) (fun i => i.1 < a + 1)).trans
        (MeasurableEquiv.prodCongr
          (MeasurableEquiv.piCongrLeft (fun _ => SpatialConfig S) eqL)
          (MeasurableEquiv.piCongrLeft (fun _ => SpatialConfig S) eqR))
    have hmp1 : MeasurePreserving e1 (pathHaar S ((a + 1) + (b + 1)))
        ((pathHaar S (a + 1)).prod (pathHaar S (b + 1))) := by
      unfold pathHaar e1
      have hA := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
        (fun _ : Fin ((a + 1) + (b + 1)) => sliceHaar S) (fun i => i.1 < a + 1)
      have hB := MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : Fin (a + 1) => sliceHaar S) eqL
      have hC := MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : Fin (b + 1) => sliceHaar S) eqR
      exact (hB.prod hC).comp hA
    have hmpA := measurePreserving_piFinSuccAbove (fun _ : Fin (a + 1) => sliceHaar S) 0
    have hmpB := measurePreserving_piFinSuccAbove (fun _ : Fin (b + 1) => sliceHaar S) 0
    have hmp2 := (hmpA.prod hmpB).comp hmp1
    let s1 : (SpatialConfig S × (Fin a → SpatialConfig S)) ×
        (SpatialConfig S × (Fin b → SpatialConfig S)) ≃ᵐ
        SpatialConfig S × ((Fin a → SpatialConfig S) ×
        (SpatialConfig S × (Fin b → SpatialConfig S))) :=
      MeasurableEquiv.prodAssoc
    let s2 : SpatialConfig S × ((Fin a → SpatialConfig S) ×
        (SpatialConfig S × (Fin b → SpatialConfig S))) ≃ᵐ
        SpatialConfig S × (SpatialConfig S ×
        ((Fin a → SpatialConfig S) × (Fin b → SpatialConfig S))) :=
      MeasurableEquiv.prodCongr (MeasurableEquiv.refl (SpatialConfig S))
        (MeasurableEquiv.prodAssoc.symm.trans
          ((MeasurableEquiv.prodCongr MeasurableEquiv.prodComm
            (MeasurableEquiv.refl (Fin b → SpatialConfig S))).trans
            MeasurableEquiv.prodAssoc))
    let s3 : SpatialConfig S × (SpatialConfig S ×
        ((Fin a → SpatialConfig S) × (Fin b → SpatialConfig S))) ≃ᵐ
        (SpatialConfig S × SpatialConfig S) ×
        ((Fin a → SpatialConfig S) × (Fin b → SpatialConfig S)) :=
      MeasurableEquiv.prodAssoc.symm
    let reorg := s1.trans (s2.trans s3)
    have hmp_s1 : MeasurePreserving s1
        (((sliceHaar S).prod (pathHaar S a)).prod ((sliceHaar S).prod (pathHaar S b)))
        ((sliceHaar S).prod ((pathHaar S a).prod ((sliceHaar S).prod (pathHaar S b)))) :=
      measurePreserving_prodAssoc (sliceHaar S) (pathHaar S a) ((sliceHaar S).prod (pathHaar S b))
    have hmp_s2 : MeasurePreserving s2
        ((sliceHaar S).prod ((pathHaar S a).prod ((sliceHaar S).prod (pathHaar S b))))
        ((sliceHaar S).prod ((sliceHaar S).prod ((pathHaar S a).prod (pathHaar S b)))) :=
      (MeasurePreserving.id (sliceHaar S)).prod
        ((measurePreserving_prodAssoc (sliceHaar S) (pathHaar S a) (pathHaar S b)).comp
          ((Measure.measurePreserving_swap.prod (MeasurePreserving.id (pathHaar S b))).comp
            (measurePreserving_prodAssoc (pathHaar S a) (sliceHaar S) (pathHaar S b)).symm))
    have hmp_s3 : MeasurePreserving s3
        ((sliceHaar S).prod ((sliceHaar S).prod ((pathHaar S a).prod (pathHaar S b))))
        (((sliceHaar S).prod (sliceHaar S)).prod ((pathHaar S a).prod (pathHaar S b))) :=
      (measurePreserving_prodAssoc (sliceHaar S) (sliceHaar S)
        ((pathHaar S a).prod (pathHaar S b))).symm
    have hmp_reorg : MeasurePreserving reorg
        (((sliceHaar S).prod (pathHaar S a)).prod ((sliceHaar S).prod (pathHaar S b)))
        (((sliceHaar S).prod (sliceHaar S)).prod ((pathHaar S a).prod (pathHaar S b))) :=
      hmp_s3.comp (hmp_s2.comp hmp_s1)
    have hcomp := hmp_reorg.comp hmp2
    have hfun : ∀ U : Fin ((a + 1) + (b + 1)) → SpatialConfig S,
        reorg ((MeasurableEquiv.prodCongr
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (a + 1) => SpatialConfig S) 0)
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (b + 1) => SpatialConfig S) 0)) (e1 U)) =
        splitEquiv U := by
      intro U
      have he1 : e1 U = (fun i : Fin (a + 1) => U ⟨i.1, by omega⟩,
          fun j : Fin (b + 1) => U ⟨a + 1 + j.1, by omega⟩) := by
        refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
        · change (MeasurableEquiv.piCongrLeft (fun _ => SpatialConfig S) eqL
            (fun x => U x.1)) i = U ⟨i.1, by omega⟩
          simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq]
          rfl
        · change (MeasurableEquiv.piCongrLeft (fun _ => SpatialConfig S) eqR
            (fun x => U x.1)) j = U ⟨a + 1 + j.1, by omega⟩
          simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq]
          rfl
      rw [he1]
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
      · rfl
      · change U ⟨a + 1 + 0, _⟩ = U ⟨a + 1, _⟩
        congr 1
      · funext i; rfl
      · funext j
        change U ⟨a + 1 + (j.1 + 1), _⟩ = U ⟨a + 2 + j.1, _⟩
        congr 1; exact Fin.ext (by dsimp; omega)
    refine ⟨splitEquiv.measurable, ?_⟩
    rw [← hcomp.map_eq]
    exact Measure.map_congr (Eventually.of_forall fun U => (hfun U).symm)
  -- Express the integrand under `splitEquiv.symm`
  have hwt_split : ∀ (U₀ U_t : SpatialConfig S)
      (W₁ : Fin a → SpatialConfig S) (W₂ : Fin b → SpatialConfig S),
      periodicPathWeight S β ((a + 1) + (b + 1)) (splitEquiv.symm ((U₀, U_t), (W₁, W₂))) =
        (openPathWeight S β a (Fin.cons (α := fun _ => SpatialConfig S) U₀ W₁) *
          wilsonTransferKernel S β (Fin.cons (α := fun _ => SpatialConfig S) U₀ W₁ (Fin.last a)) U_t) *
        (openPathWeight S β b (Fin.cons (α := fun _ => SpatialConfig S) U_t W₂) *
          wilsonTransferKernel S β (Fin.cons (α := fun _ => SpatialConfig S) U_t W₂ (Fin.last b)) U₀) := by
    intro U₀ U_t W₁ W₂
    set U := splitEquiv.symm ((U₀, U_t), (W₁, W₂))
    have hU_left : ∀ i : Fin (a + 1),
        U ⟨i.1, by omega⟩ = Fin.cons (α := fun _ => SpatialConfig S) U₀ W₁ i := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [U, splitEquiv]
      · simp [U, splitEquiv, j.2]
    have hU_right : ∀ j : Fin (b + 1),
        U ⟨a + 1 + j.1, by omega⟩ = Fin.cons (α := fun _ => SpatialConfig S) U_t W₂ j := by
      intro j
      refine Fin.cases ?_ (fun r => ?_) j
      · simp [U, splitEquiv]
      · have hr := r.2
        have hne0 : a + 1 + r.succ.1 ≠ 0 := by simp [Fin.val_succ]
        have hnlt : ¬ (a + 1 + r.succ.1 < a + 1) := by simp [Fin.val_succ]; omega
        have hne1 : a + 1 + r.succ.1 ≠ a + 1 := by simp [Fin.val_succ]
        rw [Fin.cons_succ]
        change (if h0 : a + 1 + r.succ.1 = 0 then U₀
          else if h1 : a + 1 + r.succ.1 < a + 1 then W₁ ⟨a + 1 + r.succ.1 - 1, by omega⟩
          else if h2 : a + 1 + r.succ.1 = a + 1 then U_t
          else W₂ ⟨a + 1 + r.succ.1 - (a + 2), by rw [Fin.val_succ]; omega⟩) = W₂ r
        rw [dif_neg hne0, dif_neg hnlt, dif_neg hne1]
        congr 1; exact Fin.ext (by dsimp; omega)
    unfold periodicPathWeight openPathWeight
    rw [Fin.prod_univ_add]
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [Fin.prod_univ_castSucc]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_congr rfl fun i _ => ?_
        have hi := i.2
        have h1 : (Fin.castAdd (b + 1) i.castSucc : Fin ((a + 1) + (b + 1))) = ⟨i.castSucc.1, by omega⟩ := rfl
        have h2 : (⟨((⟨i.castSucc.1, by omega⟩ : Fin ((a + 1) + (b + 1))).1 + 1) % ((a + 1) + (b + 1)),
            Nat.mod_lt _ (by omega)⟩ : Fin ((a + 1) + (b + 1))) = ⟨i.succ.1, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by simp [Fin.val_castSucc]; omega))
        rw [h1, h2, hU_left i.castSucc, hU_left i.succ]
      · have h1 : (Fin.castAdd (b + 1) (Fin.last a) : Fin ((a + 1) + (b + 1))) =
            ⟨(Fin.last a).1, by omega⟩ := rfl
        have h2 : (⟨((⟨(Fin.last a).1, by omega⟩ : Fin ((a + 1) + (b + 1))).1 + 1) % ((a + 1) + (b + 1)),
            Nat.mod_lt _ (by omega)⟩ : Fin ((a + 1) + (b + 1))) = ⟨a + 1 + (0 : Fin (b + 1)).1, by omega⟩ :=
          Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)])
        rw [h1, h2, hU_left (Fin.last a), hU_right 0, Fin.cons_zero]
    · rw [Fin.prod_univ_castSucc]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_congr rfl fun j _ => ?_
        have hj := j.2
        have h1 : (Fin.natAdd (a + 1) j.castSucc : Fin ((a + 1) + (b + 1))) =
            ⟨a + 1 + j.castSucc.1, by omega⟩ := rfl
        have h2 : (⟨((⟨a + 1 + j.castSucc.1, by omega⟩ : Fin ((a + 1) + (b + 1))).1 + 1) % ((a + 1) + (b + 1)),
            Nat.mod_lt _ (by omega)⟩ : Fin ((a + 1) + (b + 1))) =
            ⟨a + 1 + j.succ.1, by omega⟩ :=
          Fin.ext (by
            dsimp
            rw [Nat.mod_eq_of_lt (by omega)]
            omega)
        rw [h1, h2, hU_right j.castSucc, hU_right j.succ]
      · have h1 : (Fin.natAdd (a + 1) (Fin.last b) : Fin ((a + 1) + (b + 1))) =
            ⟨a + 1 + (Fin.last b).1, by omega⟩ := rfl
        have h2 : (⟨((⟨a + 1 + (Fin.last b).1, by omega⟩ : Fin ((a + 1) + (b + 1))).1 + 1) % ((a + 1) + (b + 1)),
            Nat.mod_lt _ (by omega)⟩ : Fin ((a + 1) + (b + 1))) = ⟨(0 : Fin (a + 1)).1, by omega⟩ :=
          Fin.ext (by
            dsimp
            have heq : a + 1 + b + 1 = (a + 1) + (b + 1) := by omega
            rw [heq, Nat.mod_self])
        rw [h1, h2, hU_right (Fin.last b), hU_left 0, Fin.cons_zero]
  set integrand : (Fin ((a + 1) + (b + 1)) → SpatialConfig S) → ℝ := fun U =>
    F (U ⟨0, by omega⟩) * G (U ⟨a + 1, by omega⟩) * periodicPathWeight S β ((a + 1) + (b + 1)) U
  have hint_full : Integrable integrand (pathHaar S ((a + 1) + (b + 1))) := by
    rcases F.nonneg_bound with ⟨MF, hMF0, hMF⟩
    rcases G.nonneg_bound with ⟨MG, hMG0, hMG⟩
    have hm : Measurable integrand := by
      unfold integrand periodicPathWeight
      refine ((F.measurable'.comp (measurable_pi_apply (⟨0, by omega⟩ : Fin ((a + 1) + (b + 1))))).mul
        (G.measurable'.comp (measurable_pi_apply (⟨a + 1, by omega⟩ : Fin ((a + 1) + (b + 1)))))).mul ?_
      exact Finset.measurable_prod Finset.univ fun i _ =>
        measurable_wilsonTransferKernel_comp S β (measurable_pi_apply _) (measurable_pi_apply _)
    refine Integrable.of_bound hm.aestronglyMeasurable
      (MF * MG * (kernelCMax S |β|) ^ ((a + 1) + (b + 1))) (Eventually.of_forall fun U => ?_)
    unfold integrand periodicPathWeight
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Finset.abs_prod]
    refine mul_le_mul (mul_le_mul (hMF _) (hMG _) (abs_nonneg _) hMF0) ?_
      (Finset.prod_nonneg fun _ _ => abs_nonneg _)
      (mul_nonneg hMF0 hMG0)
    calc
      ∏ i : Fin ((a + 1) + (b + 1)), |wilsonTransferKernel S β _ _|
          ≤ ∏ _i : Fin ((a + 1) + (b + 1)), kernelCMax S |β| :=
            Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => by
              rw [abs_of_pos (wilsonTransferKernel_pos S β _ _)]
              exact (wilsonTransferKernel_bounds_abs S β _ _).2
      _ = (kernelCMax S |β|) ^ ((a + 1) + (b + 1)) := by simp
  have hint_split : Integrable (fun p => integrand (splitEquiv.symm p))
      (((sliceHaar S).prod (sliceHaar S)).prod ((pathHaar S a).prod (pathHaar S b))) :=
    hmp_split.symm.integrable_comp_of_integrable hint_full
  rw [← hmp_split.symm.integral_comp' (g := integrand), integral_prod _ hint_split]
  have hinner_eq : ∀ p : SpatialConfig S × SpatialConfig S,
      (∫ q : (Fin a → SpatialConfig S) × (Fin b → SpatialConfig S),
        integrand (splitEquiv.symm (p, q)) ∂((pathHaar S a).prod (pathHaar S b))) =
      F p.1 * iterKernel S β (a + 1) p.1 p.2 * G p.2 * iterKernel S β (b + 1) p.2 p.1 := by
    rintro ⟨U₀, U_t⟩
    have hrew : ∀ q : (Fin a → SpatialConfig S) × (Fin b → SpatialConfig S),
        integrand (splitEquiv.symm ((U₀, U_t), q)) =
          (F U₀ * G U_t) *
            ((openPathWeight S β a (Fin.cons (α := fun _ => SpatialConfig S) U₀ q.1) *
              wilsonTransferKernel S β (Fin.cons (α := fun _ => SpatialConfig S) U₀ q.1 (Fin.last a)) U_t) *
            (openPathWeight S β b (Fin.cons (α := fun _ => SpatialConfig S) U_t q.2) *
              wilsonTransferKernel S β (Fin.cons (α := fun _ => SpatialConfig S) U_t q.2 (Fin.last b)) U₀)) := by
      rintro ⟨W₁, W₂⟩
      unfold integrand
      have h0 : splitEquiv.symm ((U₀, U_t), (W₁, W₂)) ⟨0, by omega⟩ = U₀ := by simp [splitEquiv]
      have ht : splitEquiv.symm ((U₀, U_t), (W₁, W₂)) ⟨a + 1, by omega⟩ = U_t := by simp [splitEquiv]
      rw [h0, ht, hwt_split U₀ U_t W₁ W₂]
    simp_rw [hrew]
    rw [integral_const_mul,
      integral_prod_mul
        (f := fun W₁ : Fin a → SpatialConfig S =>
          openPathWeight S β a (Fin.cons (α := fun _ => SpatialConfig S) U₀ W₁) *
            wilsonTransferKernel S β (Fin.cons (α := fun _ => SpatialConfig S) U₀ W₁ (Fin.last a)) U_t)
        (g := fun W₂ : Fin b → SpatialConfig S =>
          openPathWeight S β b (Fin.cons (α := fun _ => SpatialConfig S) U_t W₂) *
            wilsonTransferKernel S β (Fin.cons (α := fun _ => SpatialConfig S) U_t W₂ (Fin.last b)) U₀),
      pathIntegral_chain_eq_iterKernel S β a U₀ U_t,
      pathIntegral_chain_eq_iterKernel S β b U_t U₀]
    ring
  simp_rw [hinner_eq]
  rcases iterKernel_bounds_and_meas S β (a + 1) (by omega) with ⟨hmA, hbdA⟩
  rcases iterKernel_bounds_and_meas S β (b + 1) (by omega) with ⟨hmB, hbdB⟩
  rcases F.nonneg_bound with ⟨MF, hMF0, hMF⟩
  rcases G.nonneg_bound with ⟨MG, hMG0, hMG⟩
  have hint_UV : Integrable (fun p : SpatialConfig S × SpatialConfig S =>
      F p.1 * iterKernel S β (a + 1) p.1 p.2 * G p.2 * iterKernel S β (b + 1) p.2 p.1)
      ((sliceHaar S).prod (sliceHaar S)) := by
    have hm : Measurable (fun p : SpatialConfig S × SpatialConfig S =>
        F p.1 * iterKernel S β (a + 1) p.1 p.2 * G p.2 * iterKernel S β (b + 1) p.2 p.1) :=
      (((F.measurable'.comp measurable_fst).mul hmA).mul (G.measurable'.comp measurable_snd)).mul
        (hmB.comp measurable_swap)
    refine Integrable.of_bound hm.aestronglyMeasurable
      (MF * (kernelCMax S |β|) ^ (a + 1) * MG * (kernelCMax S |β|) ^ (b + 1))
      (Eventually.of_forall fun p => ?_)
    have hpA := lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) _) (hbdA p.1 p.2).1
    have hpB := lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) _) (hbdB p.2 p.1).1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hpA, abs_of_pos hpB]
    exact mul_le_mul
      (mul_le_mul
        (mul_le_mul (hMF p.1) (hbdA p.1 p.2).2 hpA.le hMF0)
        (hMG p.2) (abs_nonneg _) (mul_nonneg hMF0 (pow_nonneg (kernelCMax_pos S |β|).le _)))
      (hbdB p.2 p.1).2 hpB.le
      (mul_nonneg (mul_nonneg hMF0 (pow_nonneg (kernelCMax_pos S |β|).le _)) hMG0)
  rw [integral_prod _ hint_UV]

-- ============================================================================
-- Section 3: Non-Constancy of `T 1` & Correct `(r_0, ψ_0)` Vacuum Normalization
-- ============================================================================

/-- Concrete 1-plaquette square spatial slice:
    4 sites `0, 1, 2, 3`; 4 edges `e0: 0→1`, `e1: 1→2`, `e2: 3→2`, `e3: 0→3`; 1 plaquette. -/
def unitSquareSlice : SpatialSlice where
  Site := Fin 4
  Edge := Fin 4
  Plaq := Unit
  src
    | ⟨0, _⟩ => ⟨0, by omega⟩
    | ⟨1, _⟩ => ⟨1, by omega⟩
    | ⟨2, _⟩ => ⟨3, by omega⟩
    | ⟨3, _⟩ => ⟨0, by omega⟩
  dst
    | ⟨0, _⟩ => ⟨1, by omega⟩
    | ⟨1, _⟩ => ⟨2, by omega⟩
    | ⟨2, _⟩ => ⟨2, by omega⟩
    | ⟨3, _⟩ => ⟨3, by omega⟩
  p0 _ := ⟨0, by omega⟩
  p1 _ := ⟨1, by omega⟩
  p2 _ := ⟨2, by omega⟩
  p3 _ := ⟨3, by omega⟩
  loop01 _ := rfl
  loop12 _ := rfl
  loop23 _ := rfl
  loop30 _ := rfl

/-- Center-flipped configuration on `unitSquareSlice`: `z 0 = -1`, `z 1 = z 2 = z 3 = 1`. -/
def squareFlipConfig : SpatialConfig unitSquareSlice
  | ⟨0, _⟩ => su2NegOne
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1

/-- **Main Theorem 3a (`T 1` Is NOT Constant — `Z_slice` Normalization Fails):**
    On `unitSquareSlice`, for EVERY coupling `β > 0`:
      `(transferOp unitSquareSlice β 1) (fun _ => 1) > (transferOp unitSquareSlice β 1) squareFlipConfig`.
    In particular, `∀ c : ℝ, transferOp unitSquareSlice β 1 ≠ c • 1`, so neither `T 1 = 1`
    nor `(1 / Z_slice) • T 1 = 1` can hold for any scalar `Z_slice`. -/
theorem transferOp_one_not_const {β : ℝ} (hβ : 0 < β) :
    transferOp unitSquareSlice β 1 squareFlipConfig <
      transferOp unitSquareSlice β 1 (fun _ => 1) ∧
    ∀ c : ℝ, transferOp unitSquareSlice β 1 ≠ c • (1 : BoundedMeasurableObs _) := by
  have hS1 : spatialWilsonAction unitSquareSlice (fun _ => 1) = 1 := by
    unfold spatialWilsonAction plaqHolonomy
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, unitSquareSlice,
      inv_one, mul_one, halfReTr_one]
  have hSz : spatialWilsonAction unitSquareSlice squareFlipConfig = -1 := by
    unfold spatialWilsonAction plaqHolonomy
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, unitSquareSlice,
      squareFlipConfig, inv_one, mul_one]
    rw [show su2NegOne = su2NegOne * (1 : SU2Mat) from (mul_one _).symm,
      halfReTr_su2NegOne_mul, halfReTr_one]
  -- Left-multiplication by `squareFlipConfig` preserves `sliceHaar unitSquareSlice`
  let flipMul : SpatialConfig unitSquareSlice → SpatialConfig unitSquareSlice :=
    fun V e => squareFlipConfig e * V e
  have hmp_flip : MeasurePreserving flipMul (sliceHaar unitSquareSlice) (sliceHaar unitSquareSlice) := by
    unfold sliceHaar
    have hmeas : Measurable flipMul := by
      rw [measurable_pi_iff]
      intro e
      exact (continuous_const_mul (squareFlipConfig e)).measurable.comp (measurable_pi_apply e)
    refine ⟨hmeas, ?_⟩
    exact (Measure.pi_map_pi fun e =>
      (measurePreserving_mul_left su2Haar (squareFlipConfig e)).measurable.aemeasurable).trans
      (by congr 1; funext e; exact (measurePreserving_mul_left su2Haar (squareFlipConfig e)).map_eq)
  have hS_flip : ∀ V : SpatialConfig unitSquareSlice,
      spatialWilsonAction unitSquareSlice (flipMul V) = -spatialWilsonAction unitSquareSlice V := by
    intro V
    unfold spatialWilsonAction plaqHolonomy flipMul
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, unitSquareSlice,
      squareFlipConfig, one_mul]
    rw [mul_assoc, mul_assoc, mul_assoc, halfReTr_su2NegOne_mul]
    simp [mul_assoc]
  have hkin_flip : ∀ V : SpatialConfig unitSquareSlice,
      interSliceKinetic unitSquareSlice squareFlipConfig (flipMul V) =
        interSliceKinetic unitSquareSlice (fun _ => 1) V := by
    intro V
    unfold interSliceKinetic flipMul
    refine Finset.sum_congr rfl fun e _ => ?_
    have heq : squareFlipConfig e * (squareFlipConfig e * V e)⁻¹ =
        (squareFlipConfig e) * ((V e)⁻¹ * (squareFlipConfig e)⁻¹) := by
      rw [mul_inv_rev]
    rw [heq, ← mul_assoc, halfReTr_conj, one_mul]
  -- Rewrite `(T 1)(squareFlipConfig)` via change of variables `V ↦ flipMul V`
  have hTz : transferOp unitSquareSlice β 1 squareFlipConfig =
      ∫ V, Real.exp (β * interSliceKinetic unitSquareSlice (fun _ => 1) V) *
        Real.exp (-(β / 2) * (1 + spatialWilsonAction unitSquareSlice V))
        ∂(sliceHaar unitSquareSlice) := by
    have h1 : transferOp unitSquareSlice β 1 squareFlipConfig =
        ∫ V, wilsonTransferKernel unitSquareSlice β squareFlipConfig (flipMul V)
          ∂(sliceHaar unitSquareSlice) := by
      simp only [transferOp_apply, BoundedMeasurableObs.coe_one, mul_one]
      have hint : Integrable (fun V => wilsonTransferKernel unitSquareSlice β squareFlipConfig V)
          (sliceHaar unitSquareSlice) := by
        have h := kernelOp_integrable_right (sliceHaar unitSquareSlice)
          (wilsonTransferKernelBM unitSquareSlice β) 1 squareFlipConfig
        exact h.congr (Eventually.of_forall fun V => by
          change wilsonTransferKernel unitSquareSlice β squareFlipConfig V * 1 =
            wilsonTransferKernel unitSquareSlice β squareFlipConfig V
          ring)
      have hmap := integral_map (μ := sliceHaar unitSquareSlice)
        (f := fun V => wilsonTransferKernel unitSquareSlice β squareFlipConfig V)
        hmp_flip.measurable.aemeasurable (by simpa [hmp_flip.map_eq] using hint.aestronglyMeasurable)
      rw [hmp_flip.map_eq] at hmap
      exact hmap
    rw [h1]
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    dsimp only
    unfold wilsonTransferKernel
    rw [hSz, hS_flip V, hkin_flip V]
    have hcomb :
        Real.exp (β / 2 * -1) *
          Real.exp (β * interSliceKinetic unitSquareSlice (fun _ => 1) V) *
          Real.exp (β / 2 * -spatialWilsonAction unitSquareSlice V) =
        Real.exp (β * interSliceKinetic unitSquareSlice (fun _ => 1) V) *
          Real.exp (-(β / 2) * (1 + spatialWilsonAction unitSquareSlice V)) := by
      rw [mul_comm (Real.exp (β / 2 * -1)), mul_assoc, ← Real.exp_add]
      congr 2; ring
    exact hcomb
  have hT1 : transferOp unitSquareSlice β 1 (fun _ => 1) =
      ∫ V, Real.exp (β * interSliceKinetic unitSquareSlice (fun _ => 1) V) *
        Real.exp ((β / 2) * (1 + spatialWilsonAction unitSquareSlice V))
        ∂(sliceHaar unitSquareSlice) := by
    simp only [transferOp_apply, BoundedMeasurableObs.coe_one, mul_one]
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    dsimp only
    unfold wilsonTransferKernel
    rw [hS1]
    rw [mul_comm (Real.exp (β / 2 * 1)), mul_assoc, ← Real.exp_add]
    congr 2; ring
  -- Define the continuous nonnegative difference integrand `Δ(V) ≥ 0` with `Δ(1) > 0`
  let fPlus : SpatialConfig unitSquareSlice → ℝ := fun V =>
    Real.exp (β * interSliceKinetic unitSquareSlice (fun _ => 1) V) *
      Real.exp ((β / 2) * (1 + spatialWilsonAction unitSquareSlice V))
  let fMinus : SpatialConfig unitSquareSlice → ℝ := fun V =>
    Real.exp (β * interSliceKinetic unitSquareSlice (fun _ => 1) V) *
      Real.exp (-(β / 2) * (1 + spatialWilsonAction unitSquareSlice V))
  let Δ : SpatialConfig unitSquareSlice → ℝ := fun V => fPlus V - fMinus V
  have hkin_meas : Measurable (fun V => interSliceKinetic unitSquareSlice (fun _ => 1) V) :=
    measurable_interSliceKinetic_right unitSquareSlice (fun _ => 1)
  have hs_meas : Measurable (spatialWilsonAction unitSquareSlice) :=
    measurable_spatialWilsonAction unitSquareSlice
  have hS_bound : ∀ V : SpatialConfig unitSquareSlice, |spatialWilsonAction unitSquareSlice V| ≤ 1 := by
    intro V
    have h := abs_spatialWilsonAction_le unitSquareSlice V
    have hcard : Fintype.card unitSquareSlice.Plaq = 1 := Fintype.card_punit
    simpa [hcard] using h
  have hkin_bound : ∀ V : SpatialConfig unitSquareSlice,
      |interSliceKinetic unitSquareSlice (fun _ => 1) V| ≤ 4 := by
    intro V
    have h := abs_interSliceKinetic_le unitSquareSlice (fun _ => 1) V
    have hcard : Fintype.card unitSquareSlice.Edge = 4 := Fintype.card_fin 4
    simpa [hcard] using h
  have hfPlus_int : Integrable fPlus (sliceHaar unitSquareSlice) := by
    have hm : Measurable fPlus :=
      (Real.continuous_exp.measurable.comp (measurable_const.mul hkin_meas)).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_const.add hs_meas)))
    refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp (β * 4) * Real.exp (β))
      (Eventually.of_forall fun V => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
    have h1 := (abs_le.mp (hkin_bound V)).2
    have h2 := (abs_le.mp (hS_bound V)).2
    exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith))
      (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (Real.exp_pos _).le
  have hfMinus_int : Integrable fMinus (sliceHaar unitSquareSlice) := by
    have hm : Measurable fMinus :=
      (Real.continuous_exp.measurable.comp (measurable_const.mul hkin_meas)).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_const.add hs_meas)))
    refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp (β * 4) * Real.exp 0)
      (Eventually.of_forall fun V => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
    have h1 := (abs_le.mp (hkin_bound V)).2
    have h2 := (abs_le.mp (hS_bound V)).1
    exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith))
      (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (Real.exp_pos _).le
  have hΔ_cont : Continuous Δ := by
    unfold Δ fPlus fMinus
    have hk : Continuous (fun V => interSliceKinetic unitSquareSlice (fun _ => 1) V) :=
      continuous_interSliceKinetic_right unitSquareSlice (fun _ => 1)
    have hs := continuous_spatialWilsonAction unitSquareSlice
    exact ((Real.continuous_exp.comp (continuous_const.mul hk)).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.add hs)))).sub
      ((Real.continuous_exp.comp (continuous_const.mul hk)).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_const.add hs))))
  have hΔ_nn : ∀ V, 0 ≤ Δ V := by
    intro V
    unfold Δ fPlus fMinus
    have hSge : -1 ≤ spatialWilsonAction unitSquareSlice V := (abs_le.mp (hS_bound V)).1
    have harg : -(β / 2) * (1 + spatialWilsonAction unitSquareSlice V) ≤
        (β / 2) * (1 + spatialWilsonAction unitSquareSlice V) := by nlinarith
    have hexp := Real.exp_le_exp.mpr harg
    nlinarith [Real.exp_pos (β * interSliceKinetic unitSquareSlice (fun _ => 1) V)]
  have hΔ_one_pos : 0 < Δ (fun _ => 1) := by
    unfold Δ fPlus fMinus
    rw [hS1]
    have hlt : -(β / 2) * (1 + 1) < (β / 2) * (1 + 1) := by linarith
    have hexp := Real.exp_lt_exp.mpr hlt
    nlinarith [Real.exp_pos (β * interSliceKinetic unitSquareSlice (fun _ => 1) (fun _ => 1))]
  have hΔ_pos : 0 < ∫ V, Δ V ∂(sliceHaar unitSquareSlice) :=
    integral_pos_of_integrable_nonneg_nonzero hΔ_cont (hfPlus_int.sub hfMinus_int) hΔ_nn
      (ne_of_gt hΔ_one_pos)
  have hdiff : transferOp unitSquareSlice β 1 (fun _ => 1) -
      transferOp unitSquareSlice β 1 squareFlipConfig =
      ∫ V, Δ V ∂(sliceHaar unitSquareSlice) := by
    rw [hT1, hTz, ← integral_sub hfPlus_int hfMinus_int]
  have hlt : transferOp unitSquareSlice β 1 squareFlipConfig <
      transferOp unitSquareSlice β 1 (fun _ => 1) := by linarith
  refine ⟨hlt, fun c hc => ?_⟩
  have h1 := congrArg (fun f : BoundedMeasurableObs _ => f (fun _ => 1)) hc
  have h2 := congrArg (fun f : BoundedMeasurableObs _ => f squareFlipConfig) hc
  simp only [BoundedMeasurableObs.coe_smul, BoundedMeasurableObs.coe_one, mul_one] at h1 h2
  linarith

-- ----------------------------------------------------------------------------
-- Principal Eigenpair `(r_0, ψ_0)` & Ground-State Doob `h`-Transform
-- ----------------------------------------------------------------------------

/-- **Principal Eigenpair `(r_0, ψ_0)` of `transferOp S β`:**
    Explicitly packages the strictly positive principal eigenfunction `ψ_0` and
    principal eigenvalue `r_0 > 0` (`T ψ_0 = r_0 • ψ_0`, normalized `∫ ψ_0² dμ_slice = 1`,
    bounded away from `0` by `m_ψ > 0`).
    (Krein–Rutman / Jentzsch existence for strictly positive continuous symmetric
    Hilbert–Schmidt kernels on compact spaces is taken as this explicit spectral input
    and never hidden.) -/
structure PrincipalEigenpair (S : SpatialSlice) (β : ℝ) where
  r0 : ℝ
  r0_pos : 0 < r0
  ψ0 : BoundedMeasurableObs (SpatialConfig S)
  m_ψ : ℝ
  m_ψ_pos : 0 < m_ψ
  ψ0_lower : ∀ U, m_ψ ≤ ψ0 U
  eigen : transferOp S β ψ0 = r0 • ψ0
  norm_sq_eq_one : l2NormSq (sliceHaar S) ψ0 = 1

lemma PrincipalEigenpair.ψ0_pos {S : SpatialSlice} {β : ℝ} (E : PrincipalEigenpair S β)
    (U : SpatialConfig S) : 0 < E.ψ0 U :=
  lt_of_lt_of_le E.m_ψ_pos (E.ψ0_lower U)

/-- Normalized physical transfer operator `T_norm = r_0⁻¹ • T` (using the true principal
    eigenvalue `r_0`, NOT `Z_slice`). -/
def transferOpNorm {S : SpatialSlice} {β : ℝ} (E : PrincipalEigenpair S β) :
    BoundedMeasurableObs (SpatialConfig S) →ₗ[ℝ] BoundedMeasurableObs (SpatialConfig S) :=
  E.r0⁻¹ • transferOp S β

theorem transferOpNorm_eigen {S : SpatialSlice} {β : ℝ} (E : PrincipalEigenpair S β) :
    transferOpNorm E E.ψ0 = E.ψ0 := by
  unfold transferOpNorm
  change E.r0⁻¹ • transferOp S β E.ψ0 = E.ψ0
  rw [E.eigen, smul_smul, inv_mul_cancel₀ E.r0_pos.ne', one_smul]

theorem transferOpNorm_selfAdjoint {S : SpatialSlice} {β : ℝ} (E : PrincipalEigenpair S β)
    (f g : BoundedMeasurableObs (SpatialConfig S)) :
    l2Inner (sliceHaar S) f (transferOpNorm E g) =
      l2Inner (sliceHaar S) (transferOpNorm E f) g := by
  unfold transferOpNorm
  change l2Inner (sliceHaar S) f (E.r0⁻¹ • transferOp S β g) =
    l2Inner (sliceHaar S) (E.r0⁻¹ • transferOp S β f) g
  rw [l2Inner_smul_right, l2Inner_smul_left, transferOp_selfAdjoint]

/-- **Ground-State Probability Measure `dν_0 = ψ_0² dμ_slice`.** -/
def groundStateMeasure {S : SpatialSlice} {β : ℝ} (E : PrincipalEigenpair S β) :
    Measure (SpatialConfig S) :=
  (sliceHaar S).withDensity (fun U => ENNReal.ofReal ((E.ψ0 U) ^ 2))

instance isProbabilityMeasure_groundStateMeasure {S : SpatialSlice} {β : ℝ}
    (E : PrincipalEigenpair S β) :
    IsProbabilityMeasure (groundStateMeasure E) := by
  constructor
  rw [groundStateMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint : Integrable (fun U => (E.ψ0 U) ^ 2) (sliceHaar S) :=
    (E.ψ0.pow 2).integrable (sliceHaar S)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun U => sq_nonneg _)]
  change ENNReal.ofReal (l2NormSq (sliceHaar S) E.ψ0) = 1
  rw [E.norm_sq_eq_one, ENNReal.ofReal_one]

/-- Exact change-of-measure formula for Bochner integrals against `dν_0 = ψ_0² dμ_slice`:
    `∫ U, f U ∂ν_0 = ∫ U, (ψ_0 U)² * f U ∂μ_slice`. -/
theorem integral_groundStateMeasure {S : SpatialSlice} {β : ℝ}
    (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S)) :
    ∫ U, f U ∂(groundStateMeasure E) = ∫ U, (E.ψ0 U) ^ 2 * f U ∂(sliceHaar S) := by
  unfold groundStateMeasure
  have hmeas : Measurable (fun U => ENNReal.ofReal ((E.ψ0 U) ^ 2)) :=
    ENNReal.measurable_ofReal.comp (E.ψ0.measurable'.pow_const 2)
  have hlt : ∀ᵐ U ∂(sliceHaar S), ENNReal.ofReal ((E.ψ0 U) ^ 2) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp [ENNReal.toReal_ofReal (sq_nonneg (E.ψ0 U))]

/-- Reciprocal `ψ_0⁻¹` as a `BoundedMeasurableObs` (since `0 < m_ψ ≤ ψ_0 U`). -/
def invPsi0 {S : SpatialSlice} {β : ℝ} (E : PrincipalEigenpair S β) :
    BoundedMeasurableObs (SpatialConfig S) where
  toFun U := (E.ψ0 U)⁻¹
  measurable' := E.ψ0.measurable'.inv
  bounded' := ⟨E.m_ψ⁻¹, fun U => by
    rw [abs_of_pos (inv_pos.mpr (E.ψ0_pos U))]
    exact inv_anti₀ E.m_ψ_pos (E.ψ0_lower U)⟩

/-- **Doob `h`-Transformed Markov Kernel:**
    `K_P(U, V) = K(U, V) / (r_0 * ψ_0(U) * ψ_0(V))`. -/
def doobKernel {S : SpatialSlice} {β : ℝ} (E : PrincipalEigenpair S β)
    (U V : SpatialConfig S) : ℝ :=
  wilsonTransferKernel S β U V / (E.r0 * E.ψ0 U * E.ψ0 V)

lemma doobKernel_pos {S : SpatialSlice} {β : ℝ} (E : PrincipalEigenpair S β)
    (U V : SpatialConfig S) : 0 < doobKernel E U V := by
  unfold doobKernel
  exact div_pos (wilsonTransferKernel_pos S β U V)
    (mul_pos (mul_pos E.r0_pos (E.ψ0_pos U)) (E.ψ0_pos V))

lemma doobKernel_symm {S : SpatialSlice} {β : ℝ} (E : PrincipalEigenpair S β)
    (U V : SpatialConfig S) : doobKernel E U V = doobKernel E V U := by
  unfold doobKernel
  rw [wilsonTransferKernel_symm]
  ring

/-- `doobKernel` packaged as a `BoundedMeasurableKernel (SpatialConfig S)`. -/
def doobKernelBM {S : SpatialSlice} {β : ℝ} (E : PrincipalEigenpair S β) :
    BoundedMeasurableKernel (SpatialConfig S) where
  toFun := doobKernel E
  measurable' := by
    unfold Function.uncurry doobKernel
    exact (measurable_wilsonTransferKernel S β).div
      ((measurable_const.mul (E.ψ0.measurable'.comp measurable_fst)).mul
        (E.ψ0.measurable'.comp measurable_snd))
  bounded' :=
    ⟨kernelCMax S |β| / (E.r0 * E.m_ψ * E.m_ψ), fun U V => by
      rw [abs_of_pos (doobKernel_pos E U V)]
      unfold doobKernel
      refine div_le_div₀ (kernelCMax_pos S |β|).le
        (wilsonTransferKernel_bounds_abs S β U V).2
        (mul_pos (mul_pos E.r0_pos E.m_ψ_pos) E.m_ψ_pos) ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (E.ψ0_lower U) E.r0_pos.le)
        (E.ψ0_lower V) E.m_ψ_pos.le (mul_nonneg E.r0_pos.le (E.ψ0_pos U).le)⟩

/-- **Ground-State (Doob `h`-) Transformed Markov Operator `P`:**
    `(P f) U = (r_0 * ψ_0 U)⁻¹ * (T (ψ_0 * f)) U`. -/
def doobMarkovOp {S : SpatialSlice} {β : ℝ} (E : PrincipalEigenpair S β) :
    BoundedMeasurableObs (SpatialConfig S) →ₗ[ℝ] BoundedMeasurableObs (SpatialConfig S) where
  toFun f := (E.r0⁻¹ • invPsi0 E) * transferOp S β (E.ψ0 * f)
  map_add' f g := by
    ext U
    have hadd : E.ψ0 * (f + g) = E.ψ0 * f + E.ψ0 * g := by
      ext V; change E.ψ0 V * (f V + g V) = E.ψ0 V * f V + E.ψ0 V * g V; ring
    change (E.r0⁻¹ * (E.ψ0 U)⁻¹) * transferOp S β (E.ψ0 * (f + g)) U =
      (E.r0⁻¹ * (E.ψ0 U)⁻¹) * transferOp S β (E.ψ0 * f) U +
      (E.r0⁻¹ * (E.ψ0 U)⁻¹) * transferOp S β (E.ψ0 * g) U
    rw [hadd, map_add]
    change (E.r0⁻¹ * (E.ψ0 U)⁻¹) * (transferOp S β (E.ψ0 * f) U + transferOp S β (E.ψ0 * g) U) = _
    ring
  map_smul' r f := by
    ext U
    change (E.r0⁻¹ * (E.ψ0 U)⁻¹) * transferOp S β (E.ψ0 * (r • f)) U =
      r * ((E.r0⁻¹ * (E.ψ0 U)⁻¹) * transferOp S β (E.ψ0 * f) U)
    have hsmul : E.ψ0 * (r • f) = r • (E.ψ0 * f) := by
      ext V; change E.ψ0 V * (r * f V) = r * (E.ψ0 V * f V); ring
    rw [hsmul, map_smul]
    change (E.r0⁻¹ * (E.ψ0 U)⁻¹) * (r * transferOp S β (E.ψ0 * f) U) = _
    ring

@[simp] lemma doobMarkovOp_apply {S : SpatialSlice} {β : ℝ} (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (U : SpatialConfig S) :
    doobMarkovOp E f U = (E.r0 * E.ψ0 U)⁻¹ * transferOp S β (E.ψ0 * f) U := by
  change (E.r0⁻¹ * (E.ψ0 U)⁻¹) * transferOp S β (E.ψ0 * f) U = _
  rw [mul_inv]

/-- Exact integral-kernel form of `doobMarkovOp` against `groundStateMeasure E`:
    `doobMarkovOp E = kernelOp (groundStateMeasure E) (doobKernelBM E)`. -/
theorem doobMarkovOp_eq_kernelOp {S : SpatialSlice} {β : ℝ} (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) :
    doobMarkovOp E f = kernelOp (groundStateMeasure E) (doobKernelBM E) f := by
  ext U
  rw [doobMarkovOp_apply]
  change (E.r0 * E.ψ0 U)⁻¹ * (∫ V, wilsonTransferKernel S β U V * (E.ψ0 V * f V) ∂(sliceHaar S)) =
    ∫ V, doobKernel E U V * f V ∂(groundStateMeasure E)
  let hObs : BoundedMeasurableObs (SpatialConfig S) :=
    { toFun := fun V => doobKernel E U V * f V
      measurable' :=
        ((doobKernelBM E).measurable'.comp (measurable_const.prodMk measurable_id)).mul f.measurable'
      bounded' := by
        rcases (doobKernelBM E).nonneg_bound with ⟨MK, hMK0, hMK⟩
        rcases f.nonneg_bound with ⟨Mf, _, hMf⟩
        exact ⟨MK * Mf, fun V => by
          rw [abs_mul]; exact mul_le_mul (hMK U V) (hMf V) (abs_nonneg _) hMK0⟩ }
  change _ = ∫ V, hObs V ∂(groundStateMeasure E)
  rw [integral_groundStateMeasure E hObs, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  change (E.r0 * E.ψ0 U)⁻¹ * (wilsonTransferKernel S β U V * (E.ψ0 V * f V)) =
    (E.ψ0 V) ^ 2 * (wilsonTransferKernel S β U V / (E.r0 * E.ψ0 U * E.ψ0 V) * f V)
  have h1 : E.r0 ≠ 0 := E.r0_pos.ne'
  have h2 : E.ψ0 U ≠ 0 := (E.ψ0_pos U).ne'
  have h3 : E.ψ0 V ≠ 0 := (E.ψ0_pos V).ne'
  field_simp [h1, h2, h3]

/-- **Doob Property 1 (Markov / Stochastic):** `P 1 = 1`. -/
theorem doobMarkovOp_one {S : SpatialSlice} {β : ℝ} (E : PrincipalEigenpair S β) :
    doobMarkovOp E 1 = 1 := by
  ext U
  rw [doobMarkovOp_apply]
  have h1 : E.ψ0 * (1 : BoundedMeasurableObs (SpatialConfig S)) = E.ψ0 := by
    ext V; exact mul_one _
  rw [h1, E.eigen]
  change (E.r0 * E.ψ0 U)⁻¹ * (E.r0 * E.ψ0 U) = 1
  exact inv_mul_cancel₀ (mul_pos E.r0_pos (E.ψ0_pos U)).ne'

/-- **Doob Property 2 (Positivity-Preserving):** `f ≥ 0 → P f ≥ 0`. -/
theorem doobMarkovOp_nonneg {S : SpatialSlice} {β : ℝ} (E : PrincipalEigenpair S β)
    {f : BoundedMeasurableObs (SpatialConfig S)} (hf : ∀ V, 0 ≤ f V) (U : SpatialConfig S) :
    0 ≤ doobMarkovOp E f U := by
  rw [doobMarkovOp_apply]
  refine mul_nonneg (inv_nonneg.mpr (mul_pos E.r0_pos (E.ψ0_pos U)).le) ?_
  exact integral_nonneg fun V =>
    mul_nonneg (wilsonTransferKernel_pos S β U V).le (mul_nonneg (E.ψ0_pos V).le (hf V))

/-- **Doob Property 3 (Reversibility / Self-Adjointness wrt `dν_0 = ψ_0² dμ_slice`):**
    `∫ f * (P g) ∂ν_0 = ∫ (P f) * g ∂ν_0`. -/
theorem doobMarkovOp_selfAdjoint {S : SpatialSlice} {β : ℝ} (E : PrincipalEigenpair S β)
    (f g : BoundedMeasurableObs (SpatialConfig S)) :
    l2Inner (groundStateMeasure E) f (doobMarkovOp E g) =
      l2Inner (groundStateMeasure E) (doobMarkovOp E f) g := by
  rw [doobMarkovOp_eq_kernelOp, doobMarkovOp_eq_kernelOp,
    l2Inner_kernelOp_eq_osKernelPairing, l2Inner_comm, l2Inner_kernelOp_eq_osKernelPairing]
  exact osKernelPairing_symm (groundStateMeasure E) (doobKernelBM E) (doobKernel_symm E) f g

/-- **Doob Property 4a (Exact `L²` Isometry of `f ↦ ψ_0 * f`):**
    `⟨ψ_0 * f, ψ_0 * g⟩_{L²(μ_slice)} = ⟨f, g⟩_{L²(ν_0)}`. -/
theorem doobUnitary_inner {S : SpatialSlice} {β : ℝ} (E : PrincipalEigenpair S β)
    (f g : BoundedMeasurableObs (SpatialConfig S)) :
    l2Inner (sliceHaar S) (E.ψ0 * f) (E.ψ0 * g) = l2Inner (groundStateMeasure E) f g := by
  unfold l2Inner
  have h := integral_groundStateMeasure E (f * g)
  rw [show (∫ U, f U * g U ∂(groundStateMeasure E)) = ∫ U, (f * g) U ∂(groundStateMeasure E) from rfl, h]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  change (E.ψ0 U * f U) * (E.ψ0 U * g U) = (E.ψ0 U) ^ 2 * (f U * g U)
  ring

theorem doobUnitary_norm {S : SpatialSlice} {β : ℝ} (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) :
    l2Norm (sliceHaar S) (E.ψ0 * f) = l2Norm (groundStateMeasure E) f := by
  unfold l2Norm
  rw [← l2Inner_self_eq_l2NormSq, ← l2Inner_self_eq_l2NormSq, doobUnitary_inner]

/-- **Doob Property 4b (Exact Intertwining):** `T_norm (ψ_0 * f) = ψ_0 * (P f)`. -/
theorem doobUnitary_intertwines {S : SpatialSlice} {β : ℝ} (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) :
    transferOpNorm E (E.ψ0 * f) = E.ψ0 * doobMarkovOp E f := by
  ext U
  unfold transferOpNorm
  simp only [LinearMap.smul_apply, BoundedMeasurableObs.coe_smul, BoundedMeasurableObs.coe_mul,
    doobMarkovOp_apply]
  have h1 : E.r0 ≠ 0 := E.r0_pos.ne'
  have h2 : E.ψ0 U ≠ 0 := (E.ψ0_pos U).ne'
  field_simp [h1, h2]

/-- **Doob Property 4c (Exact Orthogonality Correspondence):**
    `⟨ψ_0, ψ_0 * f⟩_{L²(μ_slice)} = 0 ↔ ∫ f ∂ν_0 = 0`. -/
theorem doobUnitary_ortho_iff {S : SpatialSlice} {β : ℝ} (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) :
    l2Inner (sliceHaar S) E.ψ0 (E.ψ0 * f) = 0 ↔ IsVacOrthoObs (groundStateMeasure E) f := by
  have h1 : l2Inner (sliceHaar S) E.ψ0 (E.ψ0 * f) =
      l2Inner (sliceHaar S) (E.ψ0 * (1 : BoundedMeasurableObs (SpatialConfig S))) (E.ψ0 * f) := by
    congr 1; ext U; exact (mul_one _).symm
  rw [h1, doobUnitary_inner]
  unfold l2Inner IsVacOrthoObs
  have h2 : (∫ U, (1 : BoundedMeasurableObs (SpatialConfig S)) U * f U ∂(groundStateMeasure E)) =
      ∫ U, f U ∂(groundStateMeasure E) :=
    integral_congr_ae (Eventually.of_forall fun U => one_mul _)
  rw [h2]

/-- **Main Theorem 3b (Exact Unitary Equivalence of Excited-Sector Norm & Markov Spectral Gap):**
    For any `γ : ℝ`,
      `(∀ g, ⟨ψ_0, g⟩_{L²(μ_slice)} = 0 → ‖T_norm g‖_{L²(μ_slice)} ≤ γ * ‖g‖_{L²(μ_slice)})`
    if and only if
      `(∀ f, ∫ f ∂ν_0 = 0 → ‖P f‖_{L²(ν_0)} ≤ γ * ‖f‖_{L²(ν_0)})`. -/
theorem excited_sector_norm_equiv_doob {S : SpatialSlice} {β : ℝ} (E : PrincipalEigenpair S β)
    (γ : ℝ) :
    (∀ g : BoundedMeasurableObs (SpatialConfig S),
        l2Inner (sliceHaar S) E.ψ0 g = 0 →
        l2Norm (sliceHaar S) (transferOpNorm E g) ≤ γ * l2Norm (sliceHaar S) g) ↔
    (∀ f : BoundedMeasurableObs (SpatialConfig S),
        IsVacOrthoObs (groundStateMeasure E) f →
        l2Norm (groundStateMeasure E) (doobMarkovOp E f) ≤
          γ * l2Norm (groundStateMeasure E) f) := by
  constructor
  · intro hT f hf
    have hg : l2Inner (sliceHaar S) E.ψ0 (E.ψ0 * f) = 0 :=
      (doobUnitary_ortho_iff E f).mpr hf
    have hbound := hT (E.ψ0 * f) hg
    rw [doobUnitary_intertwines, doobUnitary_norm, doobUnitary_norm] at hbound
    exact hbound
  · intro hP g hg
    let f : BoundedMeasurableObs (SpatialConfig S) := invPsi0 E * g
    have hfg : E.ψ0 * f = g := by
      ext U
      change E.ψ0 U * ((E.ψ0 U)⁻¹ * g U) = g U
      rw [← mul_assoc, mul_inv_cancel₀ (E.ψ0_pos U).ne', one_mul]
    have hf : IsVacOrthoObs (groundStateMeasure E) f :=
      (doobUnitary_ortho_iff E f).mp (by rwa [hfg])
    have hbound := hP f hf
    rw [← hfg, doobUnitary_intertwines, doobUnitary_norm, doobUnitary_norm]
    exact hbound

/-- `P` is an exact `L²(ν_0)` contraction (`‖P f‖₂ ≤ ‖f‖₂`), hence `T_norm` is an exact
    `L²(μ_slice)` contraction (`‖T_norm g‖₂ ≤ ‖g‖₂`, i.e., `‖T‖_{L²} = r_0`). -/
theorem doobMarkovOp_l2_contraction {S : SpatialSlice} {β : ℝ} (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) :
    l2Norm (groundStateMeasure E) (doobMarkovOp E f) ≤ l2Norm (groundStateMeasure E) f := by
  rw [doobMarkovOp_eq_kernelOp]
  have hrow : ∀ U, ∫ V, (doobKernelBM E) U V ∂(groundStateMeasure E) ≤ 1 := by
    intro U
    have h1 := congrArg (fun h : BoundedMeasurableObs (SpatialConfig S) => h U)
      ((doobMarkovOp_eq_kernelOp E 1).symm.trans (doobMarkovOp_one E))
    simp only [BoundedMeasurableObs.coe_one] at h1
    have h2 : ∫ V, (doobKernelBM E) U V ∂(groundStateMeasure E) =
        kernelOp (groundStateMeasure E) (doobKernelBM E) 1 U := by
      change ∫ V, doobKernel E U V ∂(groundStateMeasure E) =
        ∫ V, doobKernel E U V * 1 ∂(groundStateMeasure E)
      exact integral_congr_ae (Eventually.of_forall fun V => (mul_one _).symm)
    linarith
  have h := symmNonnegKernelOp_l2Norm_le_of_rowSum (groundStateMeasure E) (doobKernelBM E)
    (doobKernel_symm E) (fun U V => (doobKernel_pos E U V).le) zero_le_one hrow f
  simpa using h

theorem transferOpNorm_l2_contraction {S : SpatialSlice} {β : ℝ} (E : PrincipalEigenpair S β)
    (g : BoundedMeasurableObs (SpatialConfig S)) :
    l2Norm (sliceHaar S) (transferOpNorm E g) ≤ l2Norm (sliceHaar S) g := by
  let f : BoundedMeasurableObs (SpatialConfig S) := invPsi0 E * g
  have hfg : E.ψ0 * f = g := by
    ext U
    change E.ψ0 U * ((E.ψ0 U)⁻¹ * g U) = g U
    rw [← mul_assoc, mul_inv_cancel₀ (E.ψ0_pos U).ne', one_mul]
  rw [← hfg, doobUnitary_intertwines, doobUnitary_norm, doobUnitary_norm]
  exact doobMarkovOp_l2_contraction E f

-- ============================================================================
-- Section 4: Unconditional Finite-Volume Positivity-Improvement / Doeblin Gap
-- ============================================================================

/-- **Sharp Uniform Lower Bound on the Doob Kernel `K_P(U, V) ≥ (c_min / c_max)²`:**
    Derived unconditionally from `c_min ≤ K(U, V) ≤ c_max` and `∫ ψ_0² dμ = 1`. -/
theorem doobKernel_ge_ratio_sq {S : SpatialSlice} {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (U V : SpatialConfig S) :
    (kernelCMin S β / kernelCMax S β) ^ 2 ≤ doobKernel E U V := by
  set cmin := kernelCMin S β
  set cmax := kernelCMax S β
  have hcmin : 0 < cmin := kernelCMin_pos S β
  have hcmax : 0 < cmax := kernelCMax_pos S β
  set I1 : ℝ := ∫ W, E.ψ0 W ∂(sliceHaar S)
  have hI1_pos : 0 < I1 := by
    have hle : E.m_ψ ≤ I1 := by
      calc
        E.m_ψ = ∫ _W, E.m_ψ ∂(sliceHaar S) := by rw [integral_const, probReal_univ, one_smul]
        _ ≤ I1 := integral_mono (integrable_const _) (E.ψ0.integrable (sliceHaar S)) E.ψ0_lower
    exact lt_of_lt_of_le E.m_ψ_pos hle
  -- Cauchy–Schwarz: `I1² ≤ (∫ 1²) * (∫ ψ_0²) = 1`
  have hI1_sq_le : I1 ^ 2 ≤ 1 := by
    have hcs := integral_mul_sq_le (sliceHaar S) (a := fun _ => (1 : ℝ)) (b := E.ψ0)
      (integrable_const _) ((E.ψ0.pow 2).integrable (sliceHaar S))
      (by simpa using E.ψ0.integrable (sliceHaar S))
    have h1 : (∫ W, (1 : ℝ) * E.ψ0 W ∂(sliceHaar S)) = I1 :=
      integral_congr_ae (Eventually.of_forall fun _ => one_mul _)
    have h2 : (∫ _W, (1 : ℝ) ^ 2 ∂(sliceHaar S)) = 1 := by
      simp [integral_const, probReal_univ]
    rw [h1, h2, one_mul] at hcs
    exact hcs.trans_eq E.norm_sq_eq_one
  -- Pointwise bounds on `r_0 * ψ_0(X) = ∫ W, K(X, W) * ψ_0(W) dμ`:
  have heig_upper : ∀ X, E.r0 * E.ψ0 X ≤ cmax * I1 := by
    intro X
    have heq : E.r0 * E.ψ0 X = ∫ W, wilsonTransferKernel S β X W * E.ψ0 W ∂(sliceHaar S) :=
      (congrArg (fun h : BoundedMeasurableObs (SpatialConfig S) => h X) E.eigen).symm
    rw [heq, ← integral_const_mul]
    exact integral_mono
      (kernelOp_integrable_right (sliceHaar S) (wilsonTransferKernelBM S β) E.ψ0 X)
      ((E.ψ0.integrable (sliceHaar S)).const_mul cmax)
      fun W => mul_le_mul_of_nonneg_right (wilsonTransferKernel_bounds S hβ X W).2 (E.ψ0_pos W).le
  have heig_lower : ∀ X, cmin * I1 ≤ E.r0 * E.ψ0 X := by
    intro X
    have heq : E.r0 * E.ψ0 X = ∫ W, wilsonTransferKernel S β X W * E.ψ0 W ∂(sliceHaar S) :=
      (congrArg (fun h : BoundedMeasurableObs (SpatialConfig S) => h X) E.eigen).symm
    rw [heq, ← integral_const_mul]
    exact integral_mono
      ((E.ψ0.integrable (sliceHaar S)).const_mul cmin)
      (kernelOp_integrable_right (sliceHaar S) (wilsonTransferKernelBM S β) E.ψ0 X)
      fun W => mul_le_mul_of_nonneg_right (wilsonTransferKernel_bounds S hβ X W).1 (E.ψ0_pos W).le
  -- Lower bound on `r_0`: integrate `cmin * I1 ≤ r_0 * ψ_0(X)` over `X`
  have hr0_ge : cmin ≤ E.r0 := by
    have hint : cmin * I1 ≤ E.r0 * I1 := by
      calc
        cmin * I1 = ∫ _X, (cmin * I1) ∂(sliceHaar S) := by
          rw [integral_const, probReal_univ, one_smul]
        _ ≤ ∫ X, E.r0 * E.ψ0 X ∂(sliceHaar S) :=
          integral_mono (integrable_const _) ((E.ψ0.integrable (sliceHaar S)).const_mul E.r0)
            heig_lower
        _ = E.r0 * I1 := integral_const_mul _ _
    exact le_of_mul_le_mul_right hint hI1_pos
  -- Upper bound on denominator `r_0 * ψ_0(U) * ψ_0(V) ≤ cmax² / cmin`
  have hdenom_le : E.r0 * E.ψ0 U * E.ψ0 V ≤ cmax ^ 2 / cmin := by
    have hmul : (E.r0 * E.ψ0 U) * (E.r0 * E.ψ0 V) ≤ (cmax * I1) * (cmax * I1) :=
      mul_le_mul (heig_upper U) (heig_upper V) (mul_pos E.r0_pos (E.ψ0_pos V)).le
        (mul_pos hcmax hI1_pos).le
    have hmul2 : (cmax * I1) * (cmax * I1) ≤ cmax ^ 2 := by
      have : (cmax * I1) * (cmax * I1) = cmax ^ 2 * I1 ^ 2 := by ring
      rw [this]
      nlinarith [sq_nonneg cmax]
    have hprod_le : (E.r0 * E.ψ0 U) * (E.r0 * E.ψ0 V) ≤ cmax ^ 2 := hmul.trans hmul2
    have hdiv : E.r0 * E.ψ0 U * E.ψ0 V =
        ((E.r0 * E.ψ0 U) * (E.r0 * E.ψ0 V)) / E.r0 := by
      field_simp [E.r0_pos.ne']
    rw [hdiv]
    exact div_le_div₀ (sq_nonneg cmax) hprod_le hcmin hr0_ge
  -- Combine `cmin ≤ K(U, V)` and `r_0 * ψ_0 U * ψ_0 V ≤ cmax² / cmin`
  unfold doobKernel
  have hratio : (cmin / cmax) ^ 2 = cmin / (cmax ^ 2 / cmin) := by
    field_simp [hcmin.ne', hcmax.ne']
  rw [hratio]
  exact div_le_div₀ (wilsonTransferKernel_pos S β U V).le
    (wilsonTransferKernel_bounds S hβ U V).1
    (mul_pos (mul_pos E.r0_pos (E.ψ0_pos U)) (E.ψ0_pos V))
    hdenom_le

/-- **Main Theorem 4a (Unconditional Finite-Volume Doeblin Spectral Gap for `P`):**
    For `β ≥ 0` and any `E : PrincipalEigenpair S β`, setting `ε = (c_min / c_max)² ∈ (0, 1]`,
    the Doob Markov operator `P` satisfies the strict contraction on mean-zero observables:
      `‖P f‖_{L²(ν_0)} ≤ (1 - (c_min / c_max)²) * ‖f‖_{L²(ν_0)}`
    with `1 - (c_min / c_max)² < 1`.
    **Explicit caveat:** `c_min / c_max = exp(-2 * β * (|P| + |E|))` degrades exponentially
    in spatial slice volume `|P| + |E|`; this is a genuine finite-volume gap, NOT a
    uniform-in-volume spectral gap. -/
theorem doobMarkovOp_finite_volume_doeblin_gap {S : SpatialSlice} {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) :
    0 < (kernelCMin S β / kernelCMax S β) ^ 2 ∧
    1 - (kernelCMin S β / kernelCMax S β) ^ 2 < 1 ∧
    ∀ f : BoundedMeasurableObs (SpatialConfig S),
      IsVacOrthoObs (groundStateMeasure E) f →
      l2Norm (groundStateMeasure E) (doobMarkovOp E f) ≤
        (1 - (kernelCMin S β / kernelCMax S β) ^ 2) *
          l2Norm (groundStateMeasure E) f := by
  set ε : ℝ := (kernelCMin S β / kernelCMax S β) ^ 2
  have hε_pos : 0 < ε := sq_pos_of_pos (div_pos (kernelCMin_pos S β) (kernelCMax_pos S β))
  have hratio_le : kernelCMin S β / kernelCMax S β ≤ 1 :=
    (div_le_one (kernelCMax_pos S β)).mpr (kernelCMin_le_kernelCMax S hβ)
  have hε_le : ε ≤ 1 := by
    have := pow_le_pow_left₀ (div_pos (kernelCMin_pos S β) (kernelCMax_pos S β)).le hratio_le 2
    simpa [ε] using this
  refine ⟨hε_pos, by linarith, fun f hf => ?_⟩
  -- Residual symmetric nonnegative kernel `K_rem(U, V) = K_P(U, V) - ε`
  let K_rem : BoundedMeasurableKernel (SpatialConfig S) :=
    { toFun := fun U V => doobKernel E U V - ε
      measurable' := (doobKernelBM E).measurable'.sub measurable_const
      bounded' := by
        rcases (doobKernelBM E).nonneg_bound with ⟨MK, _, hMK⟩
        exact ⟨MK + ε, fun U V => by
          have h1 : |doobKernel E U V| ≤ MK := hMK U V
          have h2 : |doobKernel E U V - ε| ≤ |doobKernel E U V| + |ε| := abs_sub _ _
          rw [abs_of_pos hε_pos] at h2
          linarith⟩ }
  have hKrem_symm : ∀ U V, K_rem U V = K_rem V U := fun U V => by
    change doobKernel E U V - ε = doobKernel E V U - ε
    rw [doobKernel_symm]
  have hKrem_nn : ∀ U V, 0 ≤ K_rem U V := fun U V => by
    change 0 ≤ doobKernel E U V - ε
    linarith [doobKernel_ge_ratio_sq hβ E U V]
  have hKrem_row : ∀ U, ∫ V, K_rem U V ∂(groundStateMeasure E) ≤ 1 - ε := by
    intro U
    have hK_row : ∫ V, doobKernel E U V ∂(groundStateMeasure E) = 1 := by
      have h1 := congrArg (fun h : BoundedMeasurableObs (SpatialConfig S) => h U)
        ((doobMarkovOp_eq_kernelOp E 1).symm.trans (doobMarkovOp_one E))
      simp only [BoundedMeasurableObs.coe_one] at h1
      have h2 : ∫ V, doobKernel E U V ∂(groundStateMeasure E) =
          kernelOp (groundStateMeasure E) (doobKernelBM E) 1 U := by
        change ∫ V, doobKernel E U V ∂(groundStateMeasure E) =
          ∫ V, doobKernel E U V * 1 ∂(groundStateMeasure E)
        exact integral_congr_ae (Eventually.of_forall fun V => (mul_one _).symm)
      linarith
    have hint_K : Integrable (fun V => doobKernel E U V) (groundStateMeasure E) := by
      have h := kernelOp_integrable_right (groundStateMeasure E) (doobKernelBM E) 1 U
      exact h.congr (Eventually.of_forall fun V => by change doobKernel E U V * 1 = doobKernel E U V; ring)
    have hsub : (∫ V, (doobKernel E U V - ε) ∂(groundStateMeasure E)) =
        (∫ V, doobKernel E U V ∂(groundStateMeasure E)) - ε := by
      rw [integral_sub hint_K (integrable_const ε), integral_const, probReal_univ, one_smul]
    change (∫ V, (doobKernel E U V - ε) ∂(groundStateMeasure E)) ≤ 1 - ε
    rw [hsub, hK_row]
  -- On mean-zero observables `f`, `P f = kernelOp ν_0 K_rem f`
  have hPf_eq : doobMarkovOp E f = kernelOp (groundStateMeasure E) K_rem f := by
    rw [doobMarkovOp_eq_kernelOp]
    ext U
    change (∫ V, doobKernel E U V * f V ∂(groundStateMeasure E)) =
      ∫ V, (doobKernel E U V - ε) * f V ∂(groundStateMeasure E)
    have hrew : (fun V => (doobKernel E U V - ε) * f V) =
        fun V => doobKernel E U V * f V - ε * f V := by
      funext V; ring
    have hint_Kf : Integrable (fun V => doobKernel E U V * f V) (groundStateMeasure E) :=
      kernelOp_integrable_right (groundStateMeasure E) (doobKernelBM E) f U
    rw [hrew, integral_sub hint_Kf ((f.integrable (groundStateMeasure E)).const_mul ε),
      integral_const_mul, hf, mul_zero, sub_zero]
  rw [hPf_eq]
  exact symmNonnegKernelOp_l2Norm_le_of_rowSum (groundStateMeasure E) K_rem
    hKrem_symm hKrem_nn (by linarith) hKrem_row f

/-- **Main Theorem 4b (Unconditional Finite-Volume Spectral Gap for `T_norm` on `ψ_0^⊥`):**
    By exact unitary equivalence (`excited_sector_norm_equiv_doob`), `T_norm` contracts the
    excited sector `ψ_0^⊥ ⊆ L²(μ_slice)` by `1 - (c_min / c_max)² < 1`. -/
theorem transferOpNorm_finite_volume_doeblin_gap {S : SpatialSlice} {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) :
    1 - (kernelCMin S β / kernelCMax S β) ^ 2 < 1 ∧
    ∀ g : BoundedMeasurableObs (SpatialConfig S),
      l2Inner (sliceHaar S) E.ψ0 g = 0 →
      l2Norm (sliceHaar S) (transferOpNorm E g) ≤
        (1 - (kernelCMin S β / kernelCMax S β) ^ 2) * l2Norm (sliceHaar S) g := by
  rcases doobMarkovOp_finite_volume_doeblin_gap hβ E with ⟨_, hlt, hP⟩
  exact ⟨hlt, (excited_sector_norm_equiv_doob E _).mpr hP⟩

-- ============================================================================
-- Section 5: Spectral-Measure Support Theorem (NO `hClust`, NO `hGap`!)
-- ============================================================================

section SpectralMeasureSupport

/-- **Main Theorem 5a (Spectral-Measure Support Theorem — Per-Vector Prefactor `C`):**
    For any finite positive Borel measure `ν` on `ℝ` and `0 ≤ ρ`, `0 ≤ M`:
    if there exists `C ≥ 0` such that for every `n : ℕ`,
      `∫ λ in Set.Icc 0 M, λ ^ n ∂ν ≤ C * ρ ^ n`,
    then `ν` has ZERO mass strictly above `ρ` on `[0, M]`:
      `ν (Set.Ioc ρ M) = 0`.
    Notice that `C` may depend arbitrarily on the vector `ψ` (`C = C_ψ`); no uniform
    prefactor across vectors is required. -/
theorem spectralMeasure_null_above_of_moment_decay
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    {M C ρ : ℝ} (hρ : 0 ≤ ρ) (_hC : 0 ≤ C)
    (hmom : ∀ n : ℕ, ∫ x in Set.Icc (0 : ℝ) M, x ^ n ∂ν ≤ C * ρ ^ n) :
    ν (Set.Ioc ρ M) = 0 := by
  -- Step 1: For any `a > ρ`, prove `ν (Set.Icc a M) = 0`.
  have hIcc_null : ∀ a : ℝ, ρ < a → ν (Set.Icc a M) = 0 := by
    intro a ha
    have ha_pos : 0 < a := lt_of_le_of_lt hρ ha
    have hsub : Set.Icc a M ⊆ Set.Icc (0 : ℝ) M :=
      fun x hx => ⟨le_trans ha_pos.le hx.1, hx.2⟩
    -- For every `n : ℕ`, `(ν (Icc a M)).toReal ≤ C * (ρ / a)^n`.
    have hbound : ∀ n : ℕ, (ν (Set.Icc a M)).toReal ≤ C * (ρ / a) ^ n := by
      intro n
      have hpow_int : IntegrableOn (fun x : ℝ => x ^ n) (Set.Icc (0 : ℝ) M) ν :=
        (continuous_pow n).continuousOn.integrableOn_compact isCompact_Icc
      have hpow_int_a : IntegrableOn (fun x : ℝ => x ^ n) (Set.Icc a M) ν :=
        hpow_int.mono_set hsub
      have h1 : a ^ n * (ν (Set.Icc a M)).toReal ≤ ∫ x in Set.Icc a M, x ^ n ∂ν := by
        calc
          a ^ n * (ν (Set.Icc a M)).toReal
              = ∫ _x in Set.Icc a M, a ^ n ∂ν := by
                rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
          _ ≤ ∫ x in Set.Icc a M, x ^ n ∂ν := by
                refine setIntegral_mono_on (integrableOn_const (measure_ne_top ν _))
                  hpow_int_a measurableSet_Icc fun x hx => ?_
                exact pow_le_pow_left₀ ha_pos.le hx.1 n
      have h2 : ∫ x in Set.Icc a M, x ^ n ∂ν ≤ ∫ x in Set.Icc (0 : ℝ) M, x ^ n ∂ν :=
        setIntegral_mono_set hpow_int
          (ae_restrict_of_forall_mem measurableSet_Icc fun x hx => pow_nonneg hx.1 n)
          (Eventually.of_forall hsub)
      have h3 : a ^ n * (ν (Set.Icc a M)).toReal ≤ C * ρ ^ n :=
        (h1.trans h2).trans (hmom n)
      have han_pos : 0 < a ^ n := pow_pos ha_pos n
      rw [div_pow, ← mul_div_assoc]
      exact (le_div_iff₀ han_pos).mpr (by linarith)
    have hratio_lt : ρ / a < 1 := (div_lt_one ha_pos).mpr ha
    have hratio_nn : 0 ≤ ρ / a := div_nonneg hρ ha_pos.le
    have htend : Tendsto (fun n : ℕ => C * (ρ / a) ^ n) atTop (𝓝 (C * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt).const_mul C
    rw [mul_zero] at htend
    have htoReal_le : (ν (Set.Icc a M)).toReal ≤ 0 :=
      ge_of_tendsto' htend hbound
    have htoReal_eq : (ν (Set.Icc a M)).toReal = 0 :=
      le_antisymm htoReal_le ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff (ν (Set.Icc a M))).mp htoReal_eq |>.resolve_right
      (measure_ne_top ν _)
  -- Step 2: Cover `Ioc ρ M` by `⋃ k : ℕ, Icc (ρ + 1 / (k + 1)) M`.
  have hcover : Set.Ioc ρ M ⊆ ⋃ k : ℕ, Set.Icc (ρ + 1 / ((k : ℝ) + 1)) M := by
    intro x hx
    rcases exists_nat_one_div_lt (sub_pos.mpr hx.1) with ⟨k, hk⟩
    refine Set.mem_iUnion.mpr ⟨k, ?_, hx.2⟩
    linarith
  have hunion_null : ν (⋃ k : ℕ, Set.Icc (ρ + 1 / ((k : ℝ) + 1)) M) = 0 :=
    measure_iUnion_null fun k => hIcc_null (ρ + 1 / ((k : ℝ) + 1)) (lt_add_of_pos_right ρ (by positivity))
  exact measure_mono_null hcover hunion_null

/-- **Main Theorem 5b (Per-Vector Operator Contraction `‖T ψ‖ ≤ ρ * ‖ψ‖` from Moment Decay):**
    If `T : H →L[ℝ] H` is self-adjoint on a real Hilbert space `H` and `ψ : H` has a finite
    Borel spectral measure `ν_ψ` supported on `[0, M]` (`ν_ψ (Icc 0 M)ᶜ = 0`) reproducing
    `⟪ψ, (T ^ n) ψ⟫ = ∫ λ in [0, M], λ^n ∂ν_ψ` for all `n : ℕ`, then any per-vector
    exponential decay `∀ n, ⟪ψ, (T ^ n) ψ⟫ ≤ C_ψ * ρ^n` (`0 ≤ ρ`, `0 ≤ C_ψ`) immediately
    implies `‖T ψ‖ ≤ ρ * ‖ψ‖` (completely eliminating the prefactor `C_ψ`!). -/
theorem norm_le_of_spectralMeasure_moment_decay
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H)
    (hSymm : ∀ u v : H, ⟪u, T v⟫ = ⟪T u, v⟫)
    {M ρ : ℝ} (hρ : 0 ≤ ρ)
    (ψ : H) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hRep : ∀ n : ℕ, ⟪ψ, ((T ^ n) ψ)⟫ = ∫ x in Set.Icc (0 : ℝ) M, x ^ n ∂ν)
    (C_ψ : ℝ) (hC : 0 ≤ C_ψ)
    (hDecay : ∀ n : ℕ, ⟪ψ, ((T ^ n) ψ)⟫ ≤ C_ψ * ρ ^ n) :
    ‖T ψ‖ ≤ ρ * ‖ψ‖ := by
  have hnull : ν (Set.Ioc ρ M) = 0 :=
    spectralMeasure_null_above_of_moment_decay ν hρ hC fun n => by
      rw [← hRep n]; exact hDecay n
  have hT2 : ‖T ψ‖ ^ 2 = ⟪ψ, ((T ^ 2) ψ)⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← hSymm, pow_two]
    rfl
  have h0 : ‖ψ‖ ^ 2 = ∫ _x in Set.Icc (0 : ℝ) M, (1 : ℝ) ∂ν := by
    have := hRep 0
    simpa [real_inner_self_eq_norm_sq] using this
  -- On `Icc 0 M`, `x ≤ ρ` holds `ν`-a.e. because `ν (Ioc ρ M) = 0`.
  have hae_le : ∀ᵐ x ∂(ν.restrict (Set.Icc (0 : ℝ) M)), x ^ 2 ≤ ρ ^ 2 := by
    have hnull_res : (ν.restrict (Set.Icc (0 : ℝ) M)) (Set.Ioc ρ M) = 0 := by
      rw [Measure.restrict_apply measurableSet_Ioc]
      exact measure_mono_null Set.inter_subset_left hnull
    have hmem_Icc : ∀ᵐ x ∂(ν.restrict (Set.Icc (0 : ℝ) M)), x ∈ Set.Icc (0 : ℝ) M :=
      ae_restrict_mem measurableSet_Icc
    have hnot_Ioc : ∀ᵐ x ∂(ν.restrict (Set.Icc (0 : ℝ) M)), x ∉ Set.Ioc ρ M :=
      compl_mem_ae_iff.mpr hnull_res
    filter_upwards [hmem_Icc, hnot_Ioc] with x hx1 hx2
    have hxle : x ≤ ρ := by
      by_contra hgt
      push Not at hgt
      exact hx2 ⟨hgt, hx1.2⟩
    exact pow_le_pow_left₀ hx1.1 hxle 2
  have hsq : ‖T ψ‖ ^ 2 ≤ (ρ * ‖ψ‖) ^ 2 := by
    rw [hT2, hRep 2, mul_pow, h0, ← integral_const_mul]
    have hpow2_int : IntegrableOn (fun x : ℝ => x ^ 2) (Set.Icc (0 : ℝ) M) ν :=
      (continuous_pow 2).continuousOn.integrableOn_compact isCompact_Icc
    have hconst_int : IntegrableOn (fun _x : ℝ => ρ ^ 2 * 1) (Set.Icc (0 : ℝ) M) ν :=
      integrableOn_const (measure_ne_top ν _)
    refine integral_mono_ae hpow2_int hconst_int ?_
    filter_upwards [hae_le] with x hx
    simpa using hx
  nlinarith [norm_nonneg (T ψ), mul_nonneg hρ (norm_nonneg ψ)]

/-- **Main Theorem 5c (Dense Observable Decay ⇒ Global Spectral Contraction on `H`):**
    If `D ⊆ H` is a dense physical observable class such that every `ψ ∈ D` admits a finite
    spectral measure `ν_ψ` on `[0, M]` with per-vector Euclidean decay
    `∃ C_ψ ≥ 0, ∀ n, ⟪ψ, (T ^ n) ψ⟫ ≤ C_ψ * ρ^n` (`0 ≤ ρ`), then
      `∀ ψ : H, ‖T ψ‖ ≤ ρ * ‖ψ‖`
    holds on ALL of `H` (NO `hClust`, NO `hGap`!). -/
theorem dense_decay_implies_global_contraction
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H)
    (hSymm : ∀ u v : H, ⟪u, T v⟫ = ⟪T u, v⟫)
    {M ρ : ℝ} (hρ : 0 ≤ ρ)
    (D : Set H) (hDense : Dense D)
    (hSpecDecay : ∀ ψ ∈ D, ∃ (ν : Measure ℝ), IsFiniteMeasure ν ∧
      (∀ n : ℕ, ⟪ψ, ((T ^ n) ψ)⟫ = ∫ x in Set.Icc (0 : ℝ) M, x ^ n ∂ν) ∧
      ∃ C_ψ : ℝ, 0 ≤ C_ψ ∧ ∀ n : ℕ, ⟪ψ, ((T ^ n) ψ)⟫ ≤ C_ψ * ρ ^ n) :
    ∀ ψ : H, ‖T ψ‖ ≤ ρ * ‖ψ‖ := by
  have hD : ∀ ψ ∈ D, ‖T ψ‖ ≤ ρ * ‖ψ‖ := by
    intro ψ hψ
    rcases hSpecDecay ψ hψ with ⟨ν, hfin, hRep, C_ψ, hC, hDec⟩
    haveI := hfin
    exact norm_le_of_spectralMeasure_moment_decay T hSymm hρ ψ ν hRep C_ψ hC hDec
  have hclosed : IsClosed {ψ : H | ‖T ψ‖ ≤ ρ * ‖ψ‖} :=
    isClosed_le (continuous_norm.comp T.continuous) (continuous_const.mul continuous_norm)
  have hsub : Set.univ ⊆ {ψ : H | ‖T ψ‖ ≤ ρ * ‖ψ‖} := by
    rw [← hDense.closure_eq]
    exact closure_minimal hD hclosed
  exact fun ψ => hsub (Set.mem_univ ψ)

/-- **Main Theorem 5d (Spectral Exclusion `spec(T) ⊆ [0, ρ]` via Resolvent Coercivity):**
    Whenever `‖T ψ‖ ≤ ρ * ‖ψ‖` for all `ψ : H`, every `μ > ρ` satisfies the strict
    lower bound `(μ - ρ) * ‖ψ‖ ≤ ‖(μ • 1 - T) ψ‖` (and coercivity
    `(μ - ρ) * ‖ψ‖² ≤ ⟪ψ, (μ • 1 - T) ψ⟫`), so `μ • 1 - T` is injective with closed
    range and `T` has no spectrum strictly above `ρ`. -/
theorem resolvent_lower_bound_above_rho
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) {ρ : ℝ}
    (hContr : ∀ ψ : H, ‖T ψ‖ ≤ ρ * ‖ψ‖)
    {μ : ℝ} (hμ : ρ < μ) (hρ : 0 ≤ ρ) (ψ : H) :
    (μ - ρ) * ‖ψ‖ ≤ ‖μ • ψ - T ψ‖ ∧
    (μ - ρ) * ‖ψ‖ ^ 2 ≤ ⟪ψ, μ • ψ - T ψ⟫ := by
  have hμ_pos : 0 < μ := lt_of_le_of_lt hρ hμ
  have h1 : (μ - ρ) * ‖ψ‖ ≤ ‖μ • ψ - T ψ‖ := by
    have hrev := norm_sub_norm_le (μ • ψ) (T ψ)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hμ_pos] at hrev
    linarith [hContr ψ]
  have h2 : (μ - ρ) * ‖ψ‖ ^ 2 ≤ ⟪ψ, μ • ψ - T ψ⟫ := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hcs : ⟪ψ, T ψ⟫ ≤ ‖ψ‖ * ‖T ψ‖ := real_inner_le_norm ψ (T ψ)
    have hle : ‖ψ‖ * ‖T ψ‖ ≤ ‖ψ‖ * (ρ * ‖ψ‖) :=
      mul_le_mul_of_nonneg_left (hContr ψ) (norm_nonneg ψ)
    nlinarith
  exact ⟨h1, h2⟩

end SpectralMeasureSupport

end

end MathIR.YM.CanonicalTransferOperatorVacuum

#print axioms MathIR.YM.CanonicalTransferOperatorVacuum.wilsonTransferKernel_symm
#print axioms MathIR.YM.CanonicalTransferOperatorVacuum.wilsonTransferKernel_bounds
#print axioms MathIR.YM.CanonicalTransferOperatorVacuum.wilsonTransferKernel_hilbertSchmidt
#print axioms MathIR.YM.CanonicalTransferOperatorVacuum.wilsonTransferKernel_gauge_invariant
#print axioms MathIR.YM.CanonicalTransferOperatorVacuum.transferOp_commutes_gauge
#print axioms MathIR.YM.CanonicalTransferOperatorVacuum.transferOp_preserves_gaugeInvariant
#print axioms MathIR.YM.CanonicalTransferOperatorVacuum.gaugeProj_gauge_invariant
#print axioms MathIR.YM.CanonicalTransferOperatorVacuum.gaugeProj_idem
#print axioms MathIR.YM.CanonicalTransferOperatorVacuum.gaugeProj_selfAdjoint
#print axioms MathIR.YM.CanonicalTransferOperatorVacuum.transferOp_comm_gaugeProj
#print axioms MathIR.YM.CanonicalTransferOperatorVacuum.openPathIntegral_eq_iter_transferOp
#print axioms MathIR.YM.CanonicalTransferOperatorVacuum.openBoundaryTwoPoint_eq_pathIntegral
#print axioms MathIR.YM.CanonicalTransferOperatorVacuum.Z_periodic_eq_kernelTrace
#print axioms MathIR.YM.CanonicalTransferOperatorVacuum.periodicTwoPoint_eq_kernelTrace
#print axioms MathIR.YM.CanonicalTransferOperatorVacuum.transferOp_one_not_const
#print axioms MathIR.YM.CanonicalTransferOperatorVacuum.doobMarkovOp_one
#print axioms MathIR.YM.CanonicalTransferOperatorVacuum.doobMarkovOp_nonneg
#print axioms MathIR.YM.CanonicalTransferOperatorVacuum.doobMarkovOp_selfAdjoint
#print axioms MathIR.YM.CanonicalTransferOperatorVacuum.excited_sector_norm_equiv_doob
#print axioms MathIR.YM.CanonicalTransferOperatorVacuum.doobMarkovOp_finite_volume_doeblin_gap
#print axioms MathIR.YM.CanonicalTransferOperatorVacuum.transferOpNorm_finite_volume_doeblin_gap
#print axioms MathIR.YM.CanonicalTransferOperatorVacuum.spectralMeasure_null_above_of_moment_decay
#print axioms MathIR.YM.CanonicalTransferOperatorVacuum.norm_le_of_spectralMeasure_moment_decay
#print axioms MathIR.YM.CanonicalTransferOperatorVacuum.dense_decay_implies_global_contraction
#print axioms MathIR.YM.CanonicalTransferOperatorVacuum.resolvent_lower_bound_above_rho
