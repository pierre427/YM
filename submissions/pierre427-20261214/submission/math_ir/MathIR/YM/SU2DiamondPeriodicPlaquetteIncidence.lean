import MathIR.YM.SU2DiamondNativeCoverBridge

/-! # Matching all plaquette incidences at a link of the diamond quotient -/

open MeasureTheory
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU24DTorusReflectionPositivityAndLargeField
open MathIR.YM.SU2DiamondTorusDiagonalReflectionPositivityBridge
open MathIR.YM.SU2DiamondNativeCover

namespace MathIR.YM.SU2DiamondPeriodicPlaquetteIncidence

variable {N : ℕ} [NeZero N]

private def edge (step : α → Fin 4 → α) (p : α × Orient4D) : Fin 4 → α × Fin 4 :=
  ![(p.1, p.2.1.1), (step p.1 p.2.1.1, p.2.1.2),
    (step p.1 p.2.1.2, p.2.1.1), (p.1, p.2.1.2)]

/-- The four link coordinates of the native plaquette, in holonomy order. -/
def nativeEdge (p : TorusPlaq N) : Fin 4 → TorusLink N := edge torusStep p

/-- The corresponding four link coordinates on the diamond torus. -/
def diamondEdge (p : DiamondPlaq N N (2*N) (2*N)) :
    Fin 4 → DiamondLink N N (2*N) (2*N) := edge stepSite p

theorem cover_nativeEdge (p : TorusPlaq N) (k : Fin 4) :
    coverLink (nativeEdge p k) = diamondEdge (coverPlaq p) k := by
  fin_cases k <;> simp [nativeEdge, diamondEdge, edge, coverLink, coverPlaq, coverSite_step]

private def deckLink (e : TorusLink N) : TorusLink N := (deckSite e.1, e.2)

private def deckPlaq (p : TorusPlaq N) : TorusPlaq N := (deckSite p.1, p.2)

omit [NeZero N] in
private theorem deckSite_invol (x : Torus4D N) : deckSite (deckSite x) = x := by
  have h : (N : ZMod (2*N)) + N = 0 := by
    rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
  funext i
  by_cases hi : i = 0 ∨ i = 3
  · simp [deckSite, hi, add_assoc, h]
  · simp [deckSite, hi]

omit [NeZero N] in
private theorem deckSite_step (x : Torus4D N) (j : Fin 4) :
    deckSite (torusStep x j) = torusStep (deckSite x) j := by
  funext i
  by_cases h : i = j
  · subst i
    by_cases hi : j = 0 ∨ j = 3 <;>
      simp [deckSite, torusStep, torusShift, hi, add_right_comm]
  · simp [deckSite, torusStep, torusShift, h]

omit [NeZero N] in
private theorem nativeEdge_deck (p : TorusPlaq N) (k : Fin 4) :
    nativeEdge (deckPlaq p) k = deckLink (nativeEdge p k) := by
  fin_cases k <;> simp [nativeEdge, edge, deckLink, deckPlaq, deckSite_step]

private theorem coverLink_eq_cases (e f : TorusLink N) (h : coverLink e = coverLink f) :
    e = f ∨ e = deckLink f := by
  have hd : e.2 = f.2 := congrArg (fun a : DiamondLink N N (2*N) (2*N) => a.2) h
  rcases (coverSite_eq_iff e.1 f.1).mp (congrArg Prod.fst h) with h | h
  · exact Or.inl (Prod.ext h hd)
  · exact Or.inr (Prod.ext h hd)

/-- An incidence includes the position in the ordered plaquette. -/
abbrev NativeIncidence (e : TorusLink N) :=
  { q : TorusPlaq N × Fin 4 // nativeEdge q.1 q.2 = e }

/-- A plaquette incidence on the diamond torus. -/
abbrev DiamondIncidence (e : DiamondLink N N (2*N) (2*N)) :=
  { q : DiamondPlaq N N (2*N) (2*N) × Fin 4 // diamondEdge q.1 q.2 = e }

/-- Project a link incidence while preserving its position in the plaquette. -/
def coverIncidence (e : TorusLink N) (q : NativeIncidence e) :
    DiamondIncidence (coverLink e) :=
  ⟨(coverPlaq q.1.1, q.1.2), by rw [← cover_nativeEdge, q.2]⟩

/-- Every diamond plaquette incidence at the projected link lifts uniquely
to an incidence at the specified native link, including plaquettes rooted
outside that link's anchor site. -/
theorem coverIncidence_bijective (e : TorusLink N) :
    Function.Bijective (coverIncidence e) := by
  constructor
  · intro a b h
    have hk : a.1.2 = b.1.2 := congrArg (fun c : DiamondIncidence (coverLink e) => c.1.2) h
    have hp : coverPlaq a.1.1 = coverPlaq b.1.1 :=
      congrArg (fun c : DiamondIncidence (coverLink e) => c.1.1) h
    have ho : a.1.1.2 = b.1.1.2 :=
      congrArg (fun p : DiamondPlaq N N (2*N) (2*N) => p.2) hp
    apply Subtype.ext
    apply Prod.ext _ hk
    rcases (coverSite_eq_iff _ _).mp (congrArg Prod.fst hp) with hs | hs
    · exact Prod.ext hs ho
    · have hd : a.1.1 = deckPlaq b.1.1 := Prod.ext hs ho
      have he := a.2
      rw [hd, hk, nativeEdge_deck, b.2] at he
      exact (deckSite_ne e.1 (congrArg Prod.fst he)).elim
  · rintro ⟨⟨p,k⟩, h⟩
    obtain ⟨q, hq⟩ := coverPlaq_surjective p
    have hlink : coverLink (nativeEdge q k) = coverLink e := by
      rw [cover_nativeEdge, hq]
      exact h
    rcases coverLink_eq_cases _ _ hlink with he | he
    · exact ⟨⟨(q,k), he⟩, Subtype.ext (Prod.ext hq rfl)⟩
    · have he' : nativeEdge (deckPlaq q) k = e := by
        rw [nativeEdge_deck, he]
        exact Prod.ext (deckSite_invol _) rfl
      have hq' : coverPlaq (deckPlaq q) = p :=
        (Prod.ext (coverSite_deck q.1) rfl : coverPlaq (deckPlaq q) = coverPlaq q).trans hq
      exact ⟨⟨(deckPlaq q,k), he'⟩, Subtype.ext (Prod.ext hq' rfl)⟩

private theorem halfPeriod_ne_zero : (N : ZMod (2*N)) ≠ 0 := by
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega : N < 2*N), ZMod.val_zero] at hv
  omega

private theorem coverSite_step_ne (x : Torus4D N) (j : Fin 4) :
    coverSite (torusStep x j) ≠ coverSite x := by
  intro h
  rcases (coverSite_eq_iff _ _).mp h with hs | hs
  · have hj := congrFun hs j
    simp only [torusStep, torusShift, Function.update_self] at hj
    have h1 : (1 : ZMod (2*N)) ≠ 0 := by
      intro hzero
      have hv := congrArg ZMod.val hzero
      have hN := Nat.pos_of_ne_zero (NeZero.ne N)
      rw [ZMod.val_one'' (by omega : 2*N ≠ 1), ZMod.val_zero] at hv
      omega
    exact h1 (add_left_cancel (hj.trans (add_zero _).symm))
  · let i : Fin 4 := if j = 0 then 3 else 0
    have hij : i ≠ j := by
      by_cases h0 : j = 0 <;> simp [i, h0, Ne.symm]
    have hi : i = 0 ∨ i = 3 := by
      by_cases h0 : j = 0 <;> simp [i, h0]
    have hh := congrFun hs i
    simp only [torusStep, torusShift, Function.update_of_ne hij, deckSite, hi, if_true] at hh
    exact halfPeriod_ne_zero (add_left_cancel (hh.symm.trans (add_zero _).symm))

/-- The deck quotient introduces no duplicated link within one plaquette,
even at the smallest positive native half-period. -/
theorem cover_nativeEdge_injective (p : TorusPlaq N) :
    Function.Injective (coverLink ∘ nativeEdge p) := by
  have hdir : p.2.1.1 ≠ p.2.1.2 := ne_of_lt p.2.2
  have h₁ := coverSite_step_ne p.1 p.2.1.1
  have h₂ := coverSite_step_ne p.1 p.2.1.2
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp_all [nativeEdge, edge, coverLink, Prod.mk.injEq, Ne.symm]

theorem diamondEdge_injective (p : DiamondPlaq N N (2*N) (2*N)) :
    Function.Injective (diamondEdge p) := by
  obtain ⟨q, rfl⟩ := coverPlaq_surjective p
  intro i j h
  exact cover_nativeEdge_injective q ((cover_nativeEdge q i).trans (h.trans (cover_nativeEdge q j).symm))

private theorem update_cover_nativeEdge (U : DiamondConfig N N (2*N) (2*N)) (u : SU2)
    (q : TorusPlaq N) {k : Fin 4} {e : TorusLink N} (he : nativeEdge q k = e) (j : Fin 4) :
    Function.update (liftField U) e u (nativeEdge q j) =
      Function.update U (coverLink e) u (diamondEdge (coverPlaq q) j) := by
  classical
  rw [← cover_nativeEdge]
  by_cases hjk : j = k
  · simp [hjk, he]
  · have hn : nativeEdge q j ≠ e := by
      intro h
      exact hjk (cover_nativeEdge_injective q (congrArg coverLink (h.trans he.symm)))
    have hd : coverLink (nativeEdge q j) ≠ coverLink e := by
      intro h
      exact hjk (cover_nativeEdge_injective q (h.trans (congrArg coverLink he.symm)))
    simp [Function.update_of_ne, hn, hd, liftField]

/-- An arbitrary replacement of the active link gives the same plaquette
holonomy in the two matched exterior fields, for every incident plaquette. -/
theorem update_incident_holonomy_eq (U : DiamondConfig N N (2*N) (2*N)) (u : SU2)
    {e : TorusLink N} (q : NativeIncidence e) :
    torusPlaqHolonomy (Function.update (liftField U) e u) q.1.1 =
      diamondPlaqHolonomy (Function.update U (coverLink e) u) (coverPlaq q.1.1) := by
  change Function.update (liftField U) e u (nativeEdge q.1.1 0) *
    Function.update (liftField U) e u (nativeEdge q.1.1 1) *
    (Function.update (liftField U) e u (nativeEdge q.1.1 2))⁻¹ *
    (Function.update (liftField U) e u (nativeEdge q.1.1 3))⁻¹ =
    Function.update U (coverLink e) u (diamondEdge (coverPlaq q.1.1) 0) *
    Function.update U (coverLink e) u (diamondEdge (coverPlaq q.1.1) 1) *
    (Function.update U (coverLink e) u (diamondEdge (coverPlaq q.1.1) 2))⁻¹ *
    (Function.update U (coverLink e) u (diamondEdge (coverPlaq q.1.1) 3))⁻¹
  simp only [update_cover_nativeEdge U u q.1.1 q.2]

/-- The sum of the incident plaquette half-traces after replacing the active
native link. Incidences count each plaquette once by edge injectivity. -/
noncomputable def nativeIncidentScore (U : TorusLink N → SU2) (e : TorusLink N) (u : SU2) : ℝ := by
  classical
  exact ∑ p : NativeIncidence e,
    SU2.halfTr (torusPlaqHolonomy (Function.update U e u) p.1.1)

/-- The matching incident score on the diamond quotient. -/
noncomputable def diamondIncidentScore (U : DiamondConfig N N (2*N) (2*N))
    (e : DiamondLink N N (2*N) (2*N)) (u : SU2) : ℝ := by
  classical
  exact ∑ p : DiamondIncidence e,
    SU2.halfTr (diamondPlaqHolonomy (Function.update U e u) p.1.1)

/-- With the exterior field pulled back from the diamond torus, the exact
single-link Wilson weights have identical incident scores. -/
theorem nativeIncidentScore_liftField (U : DiamondConfig N N (2*N) (2*N))
    (e : TorusLink N) (u : SU2) :
    nativeIncidentScore (liftField U) e u = diamondIncidentScore U (coverLink e) u := by
  classical
  let E := Equiv.ofBijective (coverIncidence e) (coverIncidence_bijective e)
  unfold nativeIncidentScore diamondIncidentScore
  rw [← E.sum_comp]
  exact Finset.sum_congr rfl (fun q _ => congrArg SU2.halfTr (update_incident_holonomy_eq U u q))

/-- Normalized expectation of a one-link test under the Haar tilt given by
its incident Wilson score. -/
noncomputable def incidentWilsonExpect (β : ℝ) (score : SU2 → ℝ) (F : SU2 → ℝ) : ℝ :=
  (∫ u, F u * Real.exp (β * score u) ∂su2Haar) /
    (∫ u, Real.exp (β * score u) ∂su2Haar)

/-- Matched exterior fields give identical normalized one-link Wilson
expectations at every coupling. The exterior marginal need not be the same. -/
theorem incidentWilsonExpect_liftField (U : DiamondConfig N N (2*N) (2*N))
    (e : TorusLink N) (β : ℝ) (F : SU2 → ℝ) :
    incidentWilsonExpect β (nativeIncidentScore (liftField U) e) F =
      incidentWilsonExpect β (diamondIncidentScore U (coverLink e)) F := by
  rw [show nativeIncidentScore (liftField U) e = diamondIncidentScore U (coverLink e) from
    funext (nativeIncidentScore_liftField U e)]

#print axioms coverIncidence_bijective
#print axioms update_incident_holonomy_eq
#print axioms incidentWilsonExpect_liftField

end MathIR.YM.SU2DiamondPeriodicPlaquetteIncidence
