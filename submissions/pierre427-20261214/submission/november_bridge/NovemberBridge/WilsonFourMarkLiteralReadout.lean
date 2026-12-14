import NovemberBridge.MatchedNativeFourMarkReturns
import NovemberBridge.WilsonFourMarkPressure

/-!
# Literal four-mark Wilson readout

The four-slab component products are ordinary four-token moments with the
same Wilson geometry and the same microscopic singleton label.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.WilsonFourMarkLiteralReadout

open MeasureTheory
open WilsonFourMarkPressure MatchedNativeFourMarkReturns

variable {g : YangMills.GaugeGroup}

/-- The two grade-preserving components of the native singleton insertion. -/
def componentToken (D : YM.Family g.core) (imaginary : Bool) (v : D.book.Token) : D.book.Token :=
  ⟨v.1, if imaginary then (⟨0, -1/2⟩ : ℂ) • (v.2 - star v.2)
    else (⟨1/2, 0⟩ : ℂ) • (v.2 + star v.2)⟩

/-- A scalar component label reads the corresponding component of Family.O. -/
theorem seen_componentToken_eq (D : YM.Family g.core) (hD : D.Makes) {N p : ℕ}
    (imaginary : Bool) (v : D.book.Token) (hfit : D.ref v.1 ≤ N)
    (x : YM.Lattice.Site (D.side N p)) (W : YM.Wilson.Config g.core (D.side N p)) :
    D.seen (componentToken D imaginary v) x W =
      if imaginary then ((D.seen v x W).im : ℂ) else ((D.seen v x W).re : ℂ) := by
  let O := D.linearO N p v.1 x
  have hstar := D.reality hD hfit v.2 x W
  have hre := congrFun (O.map_add v.2 (star v.2)) W
  have him := congrFun (O.map_sub v.2 (star v.2)) W
  cases imaginary
  · change D.O N p ((⟨1/2, 0⟩ : ℂ) • (v.2 + star v.2)) x W = ((D.O N p v.2 x W).re : ℂ)
    rw [congrFun (O.map_smul (⟨1/2, 0⟩ : ℂ) (v.2 + star v.2)) W, Pi.smul_apply,
      hre, Pi.add_apply, hstar, smul_eq_mul]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    all_goals ring
  · change D.O N p ((⟨0, -1/2⟩ : ℂ) • (v.2 - star v.2)) x W = ((D.O N p v.2 x W).im : ℂ)
    rw [congrFun (O.map_smul (⟨0, -1/2⟩ : ℂ) (v.2 - star v.2)) W, Pi.smul_apply,
      him, Pi.sub_apply, hstar, smul_eq_mul]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    all_goals ring

/-- The first and third insertions use the reflected native token. -/
def fourMarkLiteralTokens (D : YM.Family g.core) (imaginary : Bool) (v : D.book.Token) :
    Fin 4 → D.book.Token :=
  fun i => componentToken D imaginary
    (if i.val = 0 ∨ i.val = 2 then D.book.reflectedToken YM.timeAxis v else v)

private def fourMarkLiteralCenter (R w d h : ℕ) (i : Fin 4) : ℕ :=
  match i.val with
  | 0 => R
  | 1 => R+w+d
  | 2 => R+(w+d+w+h)
  | _ => R+(w+d+w+h+w+d)

/-- The literal native time sites of the four chain marks. -/
def fourMarkLiteralNodes (l : ℕ+) (R w d h : ℕ) : Fin 4 → YM.Lattice.Site l :=
  fun i => timeAnchor l (fourMarkLiteralCenter R w d h i)

/-- Select the matching real-valued slab component. -/
def componentSlab (l : ℕ+) {w : ℕ} (imaginary : Bool)
    (F : ComplexSlabMark (NovSpatialTorus l) w) : BoundedSlabMark (NovSpatialTorus l) w :=
  if imaginary then F.imPart else F.rePart

theorem componentSlab_gaugeInvariant (l : ℕ+) {w : ℕ} (imaginary : Bool)
    (F : ComplexSlabMark (NovSpatialTorus l) w) :
    IsSlabGaugeInvariant (NovSpatialTorus l) (componentSlab l imaginary F) := by
  cases imaginary
  · exact F.re_gaugeInvariant
  · exact F.im_gaugeInvariant

private theorem literal_translate_to_start (D : YM.Family g.core) {N p w a R : ℕ}
    (hg : g.core = NovSUtwo) (M : ComplexSlabMark (NovSpatialTorus (D.side N p)) w)
    (v : D.book.Token) (ha : a+w < (D.side N p).val)
    (hM : ∀ W : YM.Wilson.Config g.core (D.side N p),
      novTime3ComplexSlabMark (D.side N p) a ha M (hg ▸ W) =
        D.O N p v.2 (timeAnchor (D.side N p) (a+R)) W)
    (b : ℕ) (hb : b+w < (D.side N p).val) (W : YM.Wilson.Config g.core (D.side N p)) :
    novTime3ComplexSlabMark (D.side N p) b hb M (hg ▸ W) =
      D.O N p v.2 (timeAnchor (D.side N p) (R+b)) W := by
  let L := D.side N p
  change a+w < L.val at ha
  change b+w < L.val at hb
  let k := if a ≤ b then b-a else L.val+b-a
  have hk : k < L.val := by
    dsimp only [k]
    split_ifs <;> omega
  have hSum : a+k = b ∨ a+k = L.val+b := by
    dsimp only [k]
    split_ifs <;> omega
  have hmod : (a+k) % L.val = b := by
    have hb' : b < L.val := by omega
    dsimp only [k]
    split_ifs with hab
    · rw [show a+(b-a) = b by omega, Nat.mod_eq_of_lt hb']
    · rw [show a+(L.val+b-a) = L.val+b by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hb']
  have hsite : timeAnchor L (a+R) + nativeTimeShift L ⟨k, hk⟩ = timeAnchor L (R+b) := by
    rw [nativeTimeShift_eq_timeAnchor]
    funext μ
    by_cases hμ : μ = YM.timeAxis
    · simp only [timeAnchor, Pi.add_apply, hμ, if_pos]
      rw [← Nat.cast_add, show (a+R)+k = R+(a+k) by omega]
      rcases hSum with hSum | hSum
      · rw [hSum]
      · rw [hSum, show R+(L.val+b) = L.val+(R+b) by omega,
          Nat.cast_add, ZMod.natCast_self, zero_add]
    · simp [timeAnchor, hμ]
  rw [← novTime3ComplexSlabMark_translate L M ha hb hk hmod,
    ← cast_nativeTimeShift_translate hg, hM, familyO_translation, hsite]

theorem real_eval_integral_cast {G : YM.Gauge} (hg : G = NovSUtwo)
    (l : ℕ+) (β : ℝ) (f : YM.Wilson.Config NovSUtwo l → ℝ) :
    (∫ W : YM.Wilson.Config G l, (f (hg ▸ W) : ℂ) ∂YM.Wilson.law G l β).re =
      ∫ W, f W ∂YM.Wilson.law NovSUtwo l β := by
  subst G
  change (∫ W, (f W : ℂ) ∂YM.Wilson.law NovSUtwo l β).re = _
  rw [integral_complex_ofReal]
  rfl

theorem fourMarkChain_evalTime3_eq_product (l : ℕ+) {w : ℕ}
    (M : BoundedSlabMark (NovSpatialTorus l) w) (hM : IsSlabGaugeInvariant (NovSpatialTorus l) M)
    (d h : ℕ) (hf : 4*w+2*d+h < l.val) (W : YM.Wilson.Config NovSUtwo l) :
    (fourMarkChain l M hM d h).evalTime3 l 0
      (by rw [zero_add, fourMarkChain_span]; exact hf) W =
      novTime3SlabMark l 0 (by omega) (reflectSlabMark _ M) W *
        (novTime3SlabMark l (w+d) (by omega) M W *
          (novTime3SlabMark l (w+d+w+h) (by omega) (reflectSlabMark _ M) W *
            novTime3SlabMark l (w+d+w+h+w+d) (by omega) M W)) := by
  simp only [fourMarkChain, SlabChain.evalTime3, SlabChain.evalNov, zero_add, novTime3SlabMark]

-- Expanding the reflected and ordinary component products uses the pinned word elaborator.
set_option maxHeartbeats 1000000 in
/-- The four-mark envelope equals one literal four-token finite moment,
including for the imaginary component. The two OS conjugation signs
in the imaginary chain cancel each other. -/
theorem nativeFourMark_eq_literalFiniteMoment (D : YM.Family g.core) (hD : D.Makes)
    (v : D.book.Token) {N p : ℕ} {t : ℝ} {w d : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus (D.side N p)) w)
    (hmark : NativeSingletonLiteralMark D v N p t w d F)
    (h : ℕ) (hfit : 4*w+2*d+h < (D.side N p).val) (imaginary : Bool) :
    let L := D.side N p
    let R := max 1 (stencilRadius (D.localSection v.1).stencil)
    nativeFourMark L (β := D.beta N p) (componentSlab L imaginary F)
        (componentSlab_gaugeInvariant L imaginary F) d h hfit =
      ((YangMills.wilsonFamily D).finiteMoment N p (fourMarkLiteralTokens D imaginary v)
        (fourMarkLiteralNodes L R w d h)).re := by
  intro L R
  change 4*w+2*d+h < L.val at hfit
  let A := ⌈t / (YangMills.wilsonFamily D).mesh N⌉₊
  let a := A-R
  let vθ := D.book.reflectedToken YM.timeAxis v
  let G := reflectComplexSlabMark (NovSpatialTorus L) F
  let M := componentSlab L imaginary F
  let hM := componentSlab_gaugeInvariant L imaginary F
  obtain ⟨hw, hd, hv, hg, hWindow, hF⟩ := hmark
  change w = 2*R at hw
  change d = 2*a at hd
  change SeamDisjointWindow L a w at hWindow
  change ∀ W, novTime3ComplexSlabMark L a hWindow.hi_lt F (hg ▸ W) =
    D.O N p v.2 (timeAnchor L A) W at hF
  have ha : 0 < a := hWindow.a_pos
  have hAR : a+R = A := by dsimp [a] at ha ⊢; omega
  have hA : 2*A < L.val := by omega
  have hgeom : 2*a+w = 2*A := by omega
  have hG := nativeSingleton_reflectedMark_at_anchor D hD v N p A a w hg hWindow hv hA hgeom F hF
  rw [← hAR] at hF hG
  have hvθ : D.ref vθ.1 ≤ N := hv
  have hDirect (b : ℕ) (hb : b+w < L.val) (W : YM.Wilson.Config g.core L) :
      ((novTime3SlabMark L b hb M (hg ▸ W)) : ℂ) =
        D.seen (componentToken D imaginary v) (timeAnchor L (R+b)) W := by
    have hf := literal_translate_to_start D hg F v hWindow.hi_lt hF b hb W
    rw [seen_componentToken_eq D hD imaginary v hv]
    cases imaginary
    · exact congrArg (fun z : ℂ => (z.re : ℂ)) hf
    · exact congrArg (fun z : ℂ => (z.im : ℂ)) hf
  have hReflected (b : ℕ) (hb : b+w < L.val) (W : YM.Wilson.Config g.core L) :
      ((novTime3SlabMark L b hb (reflectSlabMark (NovSpatialTorus L) M) (hg ▸ W)) : ℂ) =
        (if imaginary then -1 else 1 : ℂ) *
          D.seen (componentToken D imaginary vθ) (timeAnchor L (R+b)) W := by
    have hG' := literal_translate_to_start D hg G vθ hWindow.hi_lt hG b hb W
    rw [seen_componentToken_eq D hD imaginary vθ hvθ]
    cases imaginary
    · change _ = (1 : ℂ) * ((D.seen vθ (timeAnchor L (R+b)) W).re : ℂ)
      rw [one_mul]
      exact congrArg (fun z : ℂ => (z.re : ℂ)) hG'
    · have hneg := congrArg Complex.im hG'
      change -(novTime3SlabMark L b hb (reflectSlabMark (NovSpatialTorus L) F.imPart)
        (hg ▸ W)) = (D.seen vθ (timeAnchor L (R+b)) W).im at hneg
      change _ = (-1 : ℂ) * ((D.seen vθ (timeAnchor L (R+b)) W).im : ℂ)
      rw [← hneg, Complex.ofReal_neg, neg_mul, one_mul, neg_neg]
      rfl
  have hspan : 0+(fourMarkChain L M hM d h).span < L.val := by
    rw [zero_add, fourMarkChain_span]
    exact hfit
  have hProduct (W : YM.Wilson.Config g.core L) :
      ((fourMarkChain L M hM d h).evalTime3 L 0 hspan (hg ▸ W) : ℂ) =
        ∏ i, D.seen (fourMarkLiteralTokens D imaginary v i)
          (fourMarkLiteralNodes L R w d h i) W := by
    rw [fourMarkChain_evalTime3_eq_product L M hM d h hfit]
    simp only [Complex.ofReal_mul]
    rw [hReflected, hDirect, hReflected, hDirect]
    rw [Fin.prod_univ_four]
    cases imaginary <;>
      simp [fourMarkLiteralTokens, fourMarkLiteralNodes, fourMarkLiteralCenter, vθ, add_assoc, mul_assoc]
  rw [YangMills.moment_eq, D.num]
  simp_rw [← hProduct]
  exact (real_eval_integral_cast hg L (D.beta N p)
    ((fourMarkChain L M hM d h).evalTime3 L 0 hspan)).symm

theorem fourMarkLiteralNodes_eq_fourMarkNodes (C : YangMills.WilsonFamily g)
    (N p R w d : ℕ) (t u : ℝ) (hw : w = 2*R) (hR : R ≤ ⌈t / C.mesh N⌉₊)
    (hd : d = 2*(⌈t / C.mesh N⌉₊ - R)) :
    fourMarkLiteralNodes (C.period p * C.denominator N) R w d ⌈u / C.mesh N⌉₊ =
      fourMarkNodes C N p R t u := by
  funext i μ
  rw [fourMarkNodes_apply]
  by_cases hμ : μ = YM.timeAxis
  · simp only [fourMarkLiteralNodes, timeAnchor, hμ, if_pos]
    apply congrArg (fun x : ℕ => (x : ZMod (C.period p * C.denominator N).val))
    fin_cases i <;> simp [fourMarkLiteralCenter, fourMarkAnchor] <;> omega
  · simp [fourMarkLiteralNodes, timeAnchor, hμ]

/-- The same component measurement uses the exact transported matched family
and the microscopic addresses converging to the fixed physical four points. -/
theorem transported_nativeFourMark_eq_literalFiniteMoment (D : YM.Family g.core) (hD : D.Makes)
    {C : YangMills.WilsonFamily g} (H : YangMills.wilsonFamily D = C) (v : D.book.Token)
    {N p : ℕ} {t u : ℝ} {w d : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus (C.period p * C.denominator N)) w)
    (hmark : TransportedNativeSingletonLiteralMark D H v N p t w d F)
    (hfit : 4*w+2*d+⌈u / C.mesh N⌉₊ < (C.period p * C.denominator N).val)
    (imaginary : Bool) :
    let L := C.period p * C.denominator N
    let R := max 1 (stencilRadius (D.localSection v.1).stencil)
    nativeFourMark L (β := C.beta N p) (componentSlab L imaginary F)
        (componentSlab_gaugeInvariant L imaginary F) d ⌈u / C.mesh N⌉₊ hfit =
      (C.finiteMoment N p (H ▸ fourMarkLiteralTokens D imaginary v)
        (fourMarkNodes C N p R t u)).re := by
  subst C
  change NativeSingletonLiteralMark D v N p t w d F at hmark
  have hBase := nativeFourMark_eq_literalFiniteMoment D hD v F hmark _ hfit imaginary
  obtain ⟨hw, hd, _, _, hWindow, _⟩ := hmark
  have hR : max 1 (stencilRadius (D.localSection v.1).stencil) ≤
      ⌈t / (YangMills.wilsonFamily D).mesh N⌉₊ := by
    have ha := hWindow.a_pos
    omega
  dsimp only at hBase ⊢
  let C₀ := YangMills.wilsonFamily D
  let R := max 1 (stencilRadius (D.localSection v.1).stencil)
  have hNodes : fourMarkLiteralNodes (D.side N p) R w d ⌈u / C₀.mesh N⌉₊ =
      fourMarkNodes C₀ N p R t u :=
    fourMarkLiteralNodes_eq_fourMarkNodes C₀ N p R _ _ t u hw hR hd
  rw [hNodes] at hBase
  exact hBase

#print axioms seen_componentToken_eq
#print axioms nativeFourMark_eq_literalFiniteMoment
#print axioms transported_nativeFourMark_eq_literalFiniteMoment

end NovemberBridge.WilsonFourMarkLiteralReadout

end
