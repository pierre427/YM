import MathIR.YM.SU2DiamondPeriodicLocalEnergyTail

/-! # Exact counts for the plaquettes in an embedded Wilson cube -/

open scoped Classical
open MeasureTheory
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar (su2Haar)
open MathIR.YM.SU2DiamondWilsonEnergyDensityTail (linkNeighborhood linkNeighborhood_mass_pos)
open MathIR.YM.SU2DiamondTorusDiagonalReflectionPositivityBridge (diamondWilsonExpect untwistedSign)
open MathIR.YM.SU2WilsonPhysicalMixingAndGap
open MathIR.YM.CanonicalStrongCouplingMixing
  (cubeBox cubeSites mem_cubeBox_iff boxPlaqs mem_linkIncidentPlaqs4D_iff)
open MathIR.YM.SU24DTorusReflectionPositivityAndLargeField
open MathIR.YM.SU2DiamondPeriodicPlaquetteIncidence
open MathIR.YM.SU2DiamondPeriodicBoxSpecification
open MathIR.YM.SU2PeriodicIntegerBoxGeometry
open MathIR.YM.SU2DiamondPeriodicLocalEnergyTail

namespace MathIR.YM.SU2PeriodicBoxSurfaceCount

private def inside (n : ℕ) (x : Site4D) : Prop :=
  ∀ i, -(n : ℤ) ≤ x i ∧ x i ≤ n

private def anchor (o : Orient4D) (x : Site4D) : Plaquette4D :=
  ⟨x,o.1.1,o.1.2,o.2⟩

private def byOrientation (s : Orient4D → Finset Site4D) : Finset Plaquette4D :=
  ((Finset.univ : Finset Orient4D).sigma s).image (fun p => anchor p.1 p.2)

private theorem card_byOrientation (s : Orient4D → Finset Site4D) :
    (byOrientation s).card = ∑ o, (s o).card := by
  unfold byOrientation
  rw [Finset.card_image_of_injective, Finset.card_sigma]
  intro a b h
  have ho : a.1 = b.1 :=
    Subtype.ext (Prod.ext (congrArg Plaquette4D.dir1 h) (congrArg Plaquette4D.dir2 h))
  exact Sigma.ext ho (heq_of_eq (congrArg Plaquette4D.site h))

private theorem mem_byOrientation (s : Orient4D → Finset Site4D) (p : Plaquette4D) :
    p ∈ byOrientation s ↔ p.site ∈ s ⟨(p.dir1,p.dir2),p.lt_dir⟩ := by
  constructor
  · intro h
    obtain ⟨⟨o,x⟩,hx,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_sigma.mp hx).2
  · intro h
    exact Finset.mem_image.mpr ⟨⟨⟨(p.dir1,p.dir2),p.lt_dir⟩,p.site⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_univ _,h⟩, rfl⟩

private noncomputable def internalAnchors (n : ℕ) (o : Orient4D) : Finset Site4D :=
  Fintype.piFinset (fun k => Finset.Icc (-(n : ℤ))
    ((n : ℤ) - if k = o.1.1 ∨ k = o.1.2 then 1 else 0))

private noncomputable def lowerFace (n : ℕ) (j : Fin 4) : Finset Site4D :=
  Fintype.piFinset fun k => if k = j then {-(n : ℤ)-1} else Finset.Icc (-(n : ℤ)) n

private theorem mem_face {n : ℕ} {j : Fin 4} {x : Site4D} :
    x ∈ lowerFace n j ↔ x j = -(n : ℤ)-1 ∧
      ∀ k, k ≠ j → -(n : ℤ) ≤ x k ∧ x k ≤ n := by
  rw [lowerFace, Fintype.mem_piFinset]
  constructor
  · intro h
    refine ⟨?_, fun k hk => ?_⟩
    · simpa using h j
    · simpa [hk] using h k
  · rintro ⟨he,h⟩ k
    by_cases hk : k = j
    · subst k; simp [he]
    · simpa [hk] using h k hk

private theorem mem_cubeSites (n : ℕ) (x : Site4D) :
    x ∈ cubeSites n ↔ inside n x := by
  simp [cubeSites, inside, Fintype.mem_piFinset]

private theorem inside_step (n : ℕ) (x : Site4D) (j : Fin 4) :
    inside n (step4D x j 1) ↔ inside n x ∧ x j < n ∨ x ∈ lowerFace n j := by
  rw [mem_face]
  constructor
  · intro h
    have hj := h j
    simp only [step4D, Function.update_self] at hj
    by_cases hbelow : x j < -(n : ℤ)
    · right
      refine ⟨by omega, fun k hk => ?_⟩
      simpa only [step4D, Function.update_of_ne hk] using h k
    · left
      refine ⟨fun k => ?_, by omega⟩
      by_cases hk : k = j
      · subst k
        omega
      · simpa only [step4D, Function.update_of_ne hk] using h k
  · rintro (⟨h,hj⟩ | ⟨he,h⟩) k <;> by_cases hk : k = j
    · subst k
      have hlow := (h j).1
      simp only [step4D, Function.update_self]
      omega
    · simpa only [step4D, Function.update_of_ne hk] using h k
    · subst k
      simp only [step4D, Function.update_self]
      omega
    · simpa only [step4D, Function.update_of_ne hk] using h k hk

private noncomputable def incidentAnchors (n : ℕ) (o : Orient4D) : Finset Site4D :=
  cubeSites n ∪ lowerFace n o.1.1 ∪ lowerFace n o.1.2

private theorem boxPlaqs_eq_byOrientation (n : ℕ) :
    boxPlaqs (cubeBox n) = byOrientation (incidentAnchors n) := by
  ext p
  rw [mem_byOrientation]
  have he : p ∈ boxPlaqs (cubeBox n) ↔ ∃ k, plaquetteLinks p k ∈ cubeBox n := by
    simp only [boxPlaqs, Finset.mem_biUnion, mem_linkIncidentPlaqs4D_iff, LinkInPlaquette]
    constructor
    · rintro ⟨e,he,k,rfl⟩
      exact ⟨k,he⟩
    · rintro ⟨k,hk⟩
      exact ⟨_,hk,k,rfl⟩
  rw [he]
  change (∃ k, plaquetteLinks p k ∈ cubeBox n) ↔
    p.site ∈ cubeSites n ∪ lowerFace n p.dir1 ∪ lowerFace n p.dir2
  simp only [Finset.mem_union, mem_cubeSites]
  constructor
  · rintro ⟨k,hk⟩
    rw [mem_cubeBox_iff] at hk
    fin_cases k
    · exact Or.inl (Or.inl hk)
    · change inside n (step4D p.site p.dir1 1) at hk
      rcases (inside_step n p.site p.dir1).mp hk with h | h
      · exact Or.inl (Or.inl h.1)
      · exact Or.inl (Or.inr h)
    · change inside n (step4D p.site p.dir2 1) at hk
      rcases (inside_step n p.site p.dir2).mp hk with h | h
      · exact Or.inl (Or.inl h.1)
      · exact Or.inr h
    · exact Or.inl (Or.inl hk)
  · rintro ((hx | hi) | hj)
    · exact ⟨0, (mem_cubeBox_iff _ _).mpr hx⟩
    · exact ⟨1, (mem_cubeBox_iff _ _).mpr ((inside_step n p.site p.dir1).mpr (Or.inr hi))⟩
    · exact ⟨2, (mem_cubeBox_iff _ _).mpr ((inside_step n p.site p.dir2).mpr (Or.inr hj))⟩

private theorem card_cubeSites (n : ℕ) : (cubeSites n).card = (2*n+1)^4 := by
  rw [cubeSites, Fintype.card_piFinset_const _ 4, Int.card_Icc]
  congr 1
  omega

private theorem card_face (n : ℕ) (j : Fin 4) : (lowerFace n j).card = (2*n+1)^3 := by
  rw [lowerFace, Fintype.card_piFinset]
  have h (k : Fin 4) : (if k = j then ({-(n : ℤ)-1} : Finset ℤ)
      else Finset.Icc (-(n : ℤ)) n).card = if k = j then 1 else 2*n+1 := by
    split_ifs
    · simp
    · rw [Int.card_Icc]; omega
  simp_rw [h]
  rw [Finset.prod_ite]
  have hh : (Finset.univ.filter (fun k : Fin 4 => ¬ k = j)).card = 3 := by
    rw [show (Finset.univ.filter (fun k : Fin 4 => ¬ k = j)) = Finset.univ.erase j by
      ext; simp [and_comm], Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  simp [hh]

private theorem cube_disjoint_face (n : ℕ) (j : Fin 4) :
    Disjoint (cubeSites n) (lowerFace n j) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hj := (mem_cubeSites n x).mp hx j
  have hyj := mem_face.mp hy
  omega

private theorem faces_disjoint (n : ℕ) {i j : Fin 4} (h : i ≠ j) :
    Disjoint (lowerFace n i) (lowerFace n j) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hi := (mem_face.mp hx).1
  have hj := (mem_face.mp hy).2 i h
  omega

/-- The centered integer cube has six families of (m^4+2m^3) incident
plaquettes, with (m=2n+1) active anchor sites per direction. -/
theorem boxPlaqs_card_exact (n : ℕ) :
    (boxPlaqs (cubeBox n)).card = 6 * ((2*n+1)^4 + 2*(2*n+1)^3) := by
  rw [boxPlaqs_eq_byOrientation, card_byOrientation]
  have h (o : Orient4D) : (incidentAnchors n o).card = (2*n+1)^4 + 2*(2*n+1)^3 := by
    unfold incidentAnchors
    rw [Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.mpr ⟨cube_disjoint_face _ _, faces_disjoint _ (ne_of_lt o.2)⟩),
      Finset.card_union_of_disjoint (cube_disjoint_face _ _), card_cubeSites, card_face, card_face]
    ring
  simp_rw [h]
  simp [card_orient4D]

private theorem internalAnchors_iff (n : ℕ) (o : Orient4D) (x : Site4D) :
    x ∈ internalAnchors n o ↔ inside n x ∧ x o.1.1 < n ∧ x o.1.2 < n := by
  simp only [internalAnchors, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · intro h
    refine ⟨fun k => ?_, ?_, ?_⟩
    · have hk := h k
      split_ifs at hk <;> omega
    · have hk := h o.1.1
      simp only [true_or, if_true] at hk
      omega
    · have hk := h o.1.2
      simp only [or_true, if_true] at hk
      omega
  · rintro ⟨hx,hi,hj⟩ k
    rcases hx k with ⟨hlo,hup⟩
    refine ⟨hlo,?_⟩
    by_cases hk : k = o.1.1 ∨ k = o.1.2
    · rw [if_pos hk]
      rcases hk with rfl | rfl <;> omega
    · simpa only [if_neg hk, sub_zero] using hup

private theorem internalInteger_iff (n : ℕ) (p : Plaquette4D) :
    p ∈ byOrientation (internalAnchors n) ↔ ∀ k, plaquetteLinks p k ∈ cubeBox n := by
  rw [mem_byOrientation, internalAnchors_iff]
  have hcompat : inside n p.site → ∀ j, inside n (step4D p.site j 1) ↔ p.site j < n := by
    intro hx j
    rw [inside_step]
    have hbad : p.site ∉ lowerFace n j :=
      fun hf => Finset.disjoint_left.mp (cube_disjoint_face n j) ((mem_cubeSites n _).mpr hx) hf
    simp [hx, hbad]
  constructor
  · rintro ⟨hx,hi,hj⟩ k
    rw [mem_cubeBox_iff]
    fin_cases k
    · exact hx
    · exact (hcompat hx p.dir1).mpr hi
    · exact (hcompat hx p.dir2).mpr hj
    · exact hx
  · intro h
    have hx : inside n p.site := (mem_cubeBox_iff _ _).mp (h 0)
    exact ⟨hx, (hcompat hx p.dir1).mp ((mem_cubeBox_iff _ _).mp (h 1)),
      (hcompat hx p.dir2).mp ((mem_cubeBox_iff _ _).mp (h 2))⟩

private theorem card_internalAnchors (n : ℕ) (o : Orient4D) :
    (internalAnchors n o).card = (2*n)^2 * (2*n+1)^2 := by
  rw [internalAnchors, Fintype.card_piFinset]
  have h (k : Fin 4) : (Finset.Icc (-(n : ℤ))
      ((n : ℤ) - if k = o.1.1 ∨ k = o.1.2 then 1 else 0)).card =
        if k = o.1.1 ∨ k = o.1.2 then 2*n else 2*n+1 := by
    split_ifs <;> rw [Int.card_Icc] <;> omega
  simp_rw [h]
  rw [Finset.prod_ite]
  have hpos : (Finset.univ.filter (fun k : Fin 4 => k = o.1.1 ∨ k = o.1.2)) = {o.1.1,o.1.2} := by
    ext; simp
  have hneg : (Finset.univ.filter (fun k : Fin 4 => ¬ (k = o.1.1 ∨ k = o.1.2))) =
      Finset.univ \ {o.1.1,o.1.2} := by
    ext; simp
  have hc : ({o.1.1,o.1.2} : Finset (Fin 4)).card = 2 := by simp [ne_of_lt o.2]
  rw [hpos, hneg, Finset.prod_const, Finset.prod_const, hc,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), hc, Finset.card_univ, Fintype.card_fin]

private theorem card_internalInteger (n : ℕ) :
    (byOrientation (internalAnchors n)).card = 6 * ((2*n)^2 * (2*n+1)^2) := by
  rw [card_byOrientation]
  simp_rw [card_internalAnchors]
  simp [card_orient4D]

private theorem mem_incidentInteger (n : ℕ) (p : Plaquette4D)
    (h : ∀ k, plaquetteLinks p k ∈ cubeBox n) : p ∈ boxPlaqs (cubeBox n) :=
  Finset.mem_biUnion.mpr ⟨_, h 0, (mem_linkIncidentPlaqs4D_iff _ _).mpr ⟨0,rfl⟩⟩

private theorem cubeLink_mem_collar {n : ℕ} {e : Link4D} (he : e ∈ cubeBox n) :
    ∃ p ∈ boxPlaqs (cubeBox n), LinkInPlaquette e p := by
  let d : Fin 4 := if e.dir = 0 then 1 else 0
  have hd : d ≠ e.dir := by by_cases h : e.dir = 0 <;> simp [d,h,Ne.symm]
  have hex : ∃ p : Plaquette4D, LinkInPlaquette e p := by
    rcases lt_or_gt_of_ne hd with h | h
    · exact ⟨⟨e.site,d,e.dir,h⟩,3,rfl⟩
    · exact ⟨⟨e.site,e.dir,d,h⟩,0,rfl⟩
  obtain ⟨p,hp⟩ := hex
  exact ⟨p,Finset.mem_biUnion.mpr ⟨e,he,(mem_linkIncidentPlaqs4D_iff _ _).mpr hp⟩,hp⟩

private theorem interior_eq_image {N n : ℕ} [NeZero N] (h : 2*n+2 < N) :
    interiorPlaqs N n = (byOrientation (internalAnchors n)).image (reducePlaq N n) := by
  ext q
  constructor
  · intro hq
    obtain ⟨hi,hactive⟩ := Finset.mem_filter.mp hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    refine Finset.mem_image.mpr ⟨p,(internalInteger_iff n p).mpr (fun k => ?_),rfl⟩
    obtain ⟨a,ha⟩ := hactive k
    let e := activeCubeEquiv n a
    have hq' : reduceLink N n e.1 = reduceLink N n (plaquetteLinks p k) :=
      (reduce_activeCubeEquiv N n a).trans (ha.trans (reduce_plaquetteLinks N n p k).symm)
    have heq := reduceLink_injOn_collar h (cubeLink_mem_collar e.2) ⟨p,hp,k,rfl⟩ hq'
    exact heq ▸ e.2
  · intro hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    have hall := (internalInteger_iff n p).mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p,mem_incidentInteger n p hall,rfl⟩, fun k => ?_⟩
    obtain ⟨a,ha⟩ := (activeCubeEquiv n).surjective ⟨plaquetteLinks p k,hall k⟩
    exact ⟨a, (reduce_activeCubeEquiv N n a).symm.trans
      ((congrArg (fun e : ↥(cubeBox n) => reduceLink N n e.1) ha).trans (reduce_plaquetteLinks N n p k))⟩

/-- There are six orientations with two shortened directions for each
wholly active plaquette family. -/
theorem interiorPlaqs_card_exact {N n : ℕ} [NeZero N] (h : 2*n+2 < N) :
    (interiorPlaqs N n).card = 6 * ((2*n)^2 * (2*n+1)^2) := by
  rw [interior_eq_image h, Finset.card_image_of_injOn, card_internalInteger]
  intro a ha b hb hab
  exact reducePlaq_injOn_boxPlaqs h
    (mem_incidentInteger n a ((internalInteger_iff n a).mp ha))
    (mem_incidentInteger n b ((internalInteger_iff n b).mp hb)) hab

/-- The crossing count has cubic order with an exact boundary correction. -/
theorem crossingPlaqs_card_exact {N n : ℕ} [NeZero N] (h : 2*n+2 < N) :
    (crossingPlaqs N n).card = 6 * (4*(2*n+1)^3 - (2*n+1)^2) := by
  have hsub : interiorPlaqs N n ⊆ incidentPlaqs N n := Finset.filter_subset _ _
  have hI : (interiorPlaqs N n).card ≤ (incidentPlaqs N n).card := Finset.card_le_card hsub
  rw [interiorPlaqs_card_exact h, incidentPlaqs,
    Finset.card_image_of_injOn (reducePlaq_injOn_boxPlaqs h), boxPlaqs_card_exact] at hI
  rw [crossingPlaqs, Finset.card_sdiff_of_subset hsub,
    incidentPlaqs, Finset.card_image_of_injOn (reducePlaq_injOn_boxPlaqs h),
    boxPlaqs_card_exact, interiorPlaqs_card_exact h]
  have hB : (2*n+1)^2 ≤ 4*(2*n+1)^3 := by
    calc
      _ = (2*n+1)^2 * 1 := by simp
      _ ≤ (2*n+1)^2 * (2*n+1) := Nat.mul_le_mul_left _ (by omega)
      _ = (2*n+1)^3 := by ring
      _ ≤ 4*(2*n+1)^3 := by omega
  zify [hI,hB]
  ring

/-- Four active links per anchor of the centered integer cube. -/
theorem activeLink_card_exact (n : ℕ) :
    Fintype.card (ActiveLink (2*n+2)) = 4 * (2*n+1)^4 := by
  rw [Fintype.card_congr (activeCubeEquiv n), Fintype.card_coe, cubeBox,
    Finset.card_image_of_injective _ (fun _ _ h => Prod.ext
      (congrArg Link4D.site h) (congrArg Link4D.dir h)), Finset.card_product,
    card_cubeSites, Finset.card_univ, Fintype.card_fin, mul_comm]

/-- The local probability bound has a strictly positive exponent at an
explicit interior threshold. The cost of all crossed plaquettes is
absorbed for cube radius at least fifteen. -/
theorem localWilson_densityTail_exp {N n : ℕ} [NeZero N] (hN : 2*n+2 < N) (hn : 15 ≤ n)
    {β : ℝ} (hβ : 0 ≤ β)
    (hlog : 16 * (-Real.log (su2Haar.real (linkNeighborhood (1/16)))) ≤ β) :
    let b : ℝ := 3/4 * (interiorPlaqs N n).card
    let C : ℝ := Real.exp (-(β/4) * (2*(n:ℝ)+1)^4)
    torusWilsonExpect N β (fun U => (localEnergyEvent N n b).indicator (fun _ => 1)
        (U ∘ nativeActive N)) ≤ C ∧
    diamondWilsonExpect β untwistedSign (fun U => (localEnergyEvent N n b).indicator (fun _ => 1)
        (U ∘ diamondActive N)) ≤ C := by
  let m : ℝ := 2*(n:ℝ)+1
  let I : ℝ := (interiorPlaqs N n).card
  let B : ℝ := (crossingPlaqs N n).card
  have hm : 30 ≤ m := by dsimp [m]; exact_mod_cast (show 30 ≤ 2*n+1 by omega)
  have hm0 : 0 ≤ m := by linarith
  have hI : I = 6 * ((m-1)^2 * m^2) := by
    dsimp [I,m]
    rw [interiorPlaqs_card_exact hN]
    push_cast
    ring
  have hB : B ≤ 24*m^3 := by
    dsimp [B,m]
    rw [crossingPlaqs_card_exact hN]
    have hsub : 6 * (4*(2*n+1)^3 - (2*n+1)^2) ≤ 6 * (4*(2*n+1)^3) :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    exact_mod_cast (show 6 * (4*(2*n+1)^3 - (2*n+1)^2) ≤ 24*(2*n+1)^3 by
      convert hsub using 1; ring)
  have hIlow : 5*m^4 ≤ I := by
    have hh : (5/6:ℝ)*m^2 ≤ (m-1)^2 := by
      nlinarith only [mul_nonneg hm0 (sub_nonneg.mpr hm)]
    rw [hI]
    nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg m)]
  have hBup : B ≤ (4/5:ℝ)*m^4 := by
    have hh := mul_le_mul_of_nonneg_right hm (pow_nonneg hm0 3)
    nlinarith only [hB, hh]
  have hmargin : (1/2:ℝ)*m^4 ≤ I/2 - (1/16:ℝ)*I - 2*B := by
    calc
      _ ≤ (7/16:ℝ)*(5*m^4) - 2*((4/5:ℝ)*m^4) := by
        nlinarith only [pow_nonneg hm0 4]
      _ ≤ (7/16:ℝ)*I - 2*B :=
        sub_le_sub (mul_le_mul_of_nonneg_left hIlow (by norm_num))
          (mul_le_mul_of_nonneg_left hBup (by norm_num))
      _ = _ := by ring
  have hIpos : 0 < I := lt_of_lt_of_le (by positivity : 0 < 5*m^4) hIlow
  have hprob := fullWilson_localEnergyTail hN hβ (δ := 1/16)
    (a := I/2) (b := 3/4*I) (by norm_num) (by linarith)
  have htail : localTailBound N n β (1/16) (I/2) ≤ Real.exp (-(β/4)*m^4) := by
    unfold localTailBound
    rw [activeLink_card_exact, ← Real.exp_log (linkNeighborhood_mass_pos (by norm_num : 0 < (1/16:ℝ))),
      ← Real.exp_nat_mul, ← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    push_cast
    change -β * (I/2 - (1/16:ℝ)*I - 2*B) -
      4*m^4 * Real.log (su2Haar.real (linkNeighborhood (1/16))) ≤ -(β/4)*m^4
    nlinarith only [mul_le_mul_of_nonneg_left hmargin hβ,
      mul_le_mul_of_nonneg_right hlog (pow_nonneg hm0 4)]
  exact ⟨hprob.1.trans htail, hprob.2.trans htail⟩

#print axioms boxPlaqs_card_exact
#print axioms interiorPlaqs_card_exact
#print axioms crossingPlaqs_card_exact
#print axioms localWilson_densityTail_exp

end MathIR.YM.SU2PeriodicBoxSurfaceCount
