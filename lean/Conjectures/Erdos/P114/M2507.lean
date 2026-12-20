import Conjectures.Erdos.P114.M0017
import Conjectures.Erdos.P114.M2501
section
open Metric
namespace EHP.Certificates
structure QuinticShapeBox where
  u : IntRectangle
  v : IntRectangle
  deriving Inhabited
namespace QuinticShapeBox
def Contains (B : QuinticShapeBox) (s : ℕ) (u v : ℂ) : Prop :=
  B.u.Contains ((s:ℂ)*u) ∧ B.v.Contains ((s:ℂ)*v)
def fRect (B : QuinticShapeBox) (s : ℕ) : IntRectangle :=
  let T := B.v.sub B.u
  let S := (B.u.add B.v).sub (.realPoint s)
  (((IntRectangle.realPoint (2*(s:ℤ)^2)).add (.scale 2 T.square)).add S.square).neg
def gRect (B : QuinticShapeBox) (s : ℕ) : IntRectangle :=
  let T := B.v.sub B.u
  let S := (B.u.add B.v).sub (.realPoint s)
  S.mul ((IntRectangle.realPoint ((s:ℤ)^2)).sub T.square)
def rootDiff (B : QuinticShapeBox) (s : ℕ) (i : QuinticPair) : IntRectangle :=
  i.apply (.realPoint 0) (.realPoint s) B.u B.v fun a b _ _ => b.sub a
def chordEval (a b c d : IntRectangle) : IntRectangle :=
  let δ := b.sub a
  let δ₂ := δ.square
  let m := a.add b
  let term := (m.sub (.scale 2 c)).mul (m.sub (.scale 2 d))
  (δ₂.mul δ).neg.mul ((IntRectangle.scale 5 term).add δ₂)
def chordRect (B : QuinticShapeBox) (s : ℕ) (i : QuinticPair) : IntRectangle :=
  i.apply (.realPoint 0) (.realPoint s) B.u B.v chordEval
def cap (s : ℕ) : ℤ := 400*(s:ℤ)^10
def chordUpper (B : QuinticShapeBox) (s : ℕ) : ℤ :=
  let e (i : QuinticPair) := (B.chordRect s i).normSq.hi
  max (max (max (e .ab) (e .ac)) (e .ad)) (max (max (e .bc) (e .bd)) (e .cd))
def upper (B : QuinticShapeBox) (s : ℕ) : ℤ := min (cap s) (B.chordUpper s)
private theorem nat_point (s : ℕ) : (IntRectangle.realPoint s).Contains (s:ℂ) := by
  simpa only [Int.cast_natCast] using IntRectangle.realPoint_mem (s:ℤ)
theorem fRect_mem {B : QuinticShapeBox} {s : ℕ} {u v : ℂ} (h : B.Contains s u v) :
    (B.fRect s).Contains (16*(s:ℂ)^2*quinticShapeF u v) := by
  have h2 := IntRectangle.realPoint_mem (2*(s:ℤ)^2)
  have hT := IntRectangle.sub_mem h.2 h.1
  have hS := IntRectangle.sub_mem (IntRectangle.add_mem h.1 h.2) (nat_point s)
  have hh := IntRectangle.neg_mem (IntRectangle.add_mem (IntRectangle.add_mem h2
    (IntRectangle.scale_mem 2 (IntRectangle.square_mem hT))) (IntRectangle.square_mem hS))
  change (B.fRect s).Contains _ at hh
  convert hh using 1
  push_cast
  unfold quinticShapeF
  ring
theorem gRect_mem {B : QuinticShapeBox} {s : ℕ} {u v : ℂ} (h : B.Contains s u v) :
    (B.gRect s).Contains (32*(s:ℂ)^3*quinticShapeG u v) := by
  have hT := IntRectangle.sub_mem h.2 h.1
  have hS := IntRectangle.sub_mem (IntRectangle.add_mem h.1 h.2) (nat_point s)
  have hh := IntRectangle.mul_mem hS (IntRectangle.sub_mem
    (IntRectangle.realPoint_mem ((s:ℤ)^2)) (IntRectangle.square_mem hT))
  change (B.gRect s).Contains _ at hh
  convert hh using 1
  push_cast
  unfold quinticShapeG
  ring
private theorem chordEval_mem {A B C D : IntRectangle} {a b c d : ℂ}
    (ha : A.Contains a) (hb : B.Contains b) (hc : C.Contains c) (hd : D.Contains d) :
    (chordEval A B C D).Contains (quinticRawChord a b c d) := by
  have hδ := IntRectangle.sub_mem hb ha
  have h2 := IntRectangle.square_mem hδ
  have hm := IntRectangle.add_mem ha hb
  have ht := IntRectangle.mul_mem (IntRectangle.sub_mem hm (IntRectangle.scale_mem 2 hc))
    (IntRectangle.sub_mem hm (IntRectangle.scale_mem 2 hd))
  have hh := IntRectangle.mul_mem (IntRectangle.neg_mem (IntRectangle.mul_mem h2 hδ))
    (IntRectangle.add_mem (IntRectangle.scale_mem 5 ht) h2)
  change (chordEval A B C D).Contains _ at hh
  convert hh using 1
  unfold quinticRawChord
  ring
theorem chordRect_mem {B : QuinticShapeBox} {s : ℕ} {u v : ℂ} (h : B.Contains s u v) (i : QuinticPair) :
    (B.chordRect s i).Contains (24*(s:ℂ)^5*quinticValueChord u v i) := by
  rw [←quintic_scaled_chord]
  have hzero : (IntRectangle.realPoint 0).Contains (0:ℂ) := by simpa using nat_point 0
  cases i <;> apply chordEval_mem <;> first | exact h.1 | exact h.2 | exact nat_point s | exact hzero
theorem rootDiff_lower {B : QuinticShapeBox} {s : ℕ} {u v : ℂ} (h : B.Contains s u v)
    (H : QuinticShapeData u v) (i : QuinticPair) : (B.rootDiff s i).normSq.lo ≤ (s:ℤ)^2 := by
  have hzero : (IntRectangle.realPoint 0).Contains (0:ℂ) := by simpa using nat_point 0
  have aux {I J : IntRectangle} {a b : ℂ} (ha : I.Contains ((s:ℂ)*a))
      (hb : J.Contains ((s:ℂ)*b)) (hab : ‖b-a‖≤1) : (J.sub I).normSq.lo≤(s:ℤ)^2 := by
    have hh := (IntRectangle.normSq_mem (IntRectangle.sub_mem hb ha)).1
    rw [←mul_sub,norm_mul,Complex.norm_natCast] at hh
    have hn : (s:ℝ)*‖b-a‖≤s := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg s)
    exact_mod_cast hh.trans (pow_le_pow_left₀ (by positivity) hn 2)
  have hz : (IntRectangle.realPoint 0).Contains ((s:ℂ)*0) := by simpa using hzero
  have hs : (IntRectangle.realPoint s).Contains ((s:ℂ)*1) := by simpa using nat_point s
  have hsym : ‖v-u‖≤1 := by simpa only [norm_sub_rev v u] using H.uv
  cases i with
  | ab => exact aux hz hs (by norm_num)
  | ac => exact aux hz h.1 (by simpa only [sub_zero] using H.u₀)
  | ad => exact aux hz h.2 (by simpa only [sub_zero] using H.v₀)
  | bc => exact aux hs h.1 H.u₁
  | bd => exact aux hs h.2 H.v₁
  | cd => exact aux h.1 h.2 hsym
theorem diameter_le_cap {s : ℕ} {u v : ℂ} (H : QuinticShapeData u v) :
    (24*(s:ℝ)^5*diam (quinticShapeValues u v))^2 ≤ (cap s:ℝ) := by
  have hg := mul_le_mul_of_nonneg_left H.diameter (by positivity : 0≤24*(s:ℝ)^5)
  have hh := pow_le_pow_left₀ (by positivity : 0≤24*(s:ℝ)^5*diam (quinticShapeValues u v)) hg 2
  convert hh using 1
  simp only [cap,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat]
  ring
theorem diameter_le_upper {B : QuinticShapeBox} {s : ℕ} {u v : ℂ}
    (h : B.Contains s u v) (H : QuinticShapeData u v) :
    (24*(s:ℝ)^5*diam (quinticShapeValues u v))^2 ≤ (B.upper s:ℝ) := by
  rw [upper,Int.cast_min]
  refine le_min (diameter_le_cap H) (quintic_shape_diameter_sq_of_chords u v _ _ ?_)
  intro i
  have hb := (IntRectangle.normSq_mem (chordRect_mem h i)).2
  have hmax : (B.chordRect s i).normSq.hi≤B.chordUpper s := by
    cases i <;> simp [chordUpper,le_max_iff]
  have hm : ‖(24:ℂ)*(s:ℂ)^5*quinticValueChord u v i‖ =
      24*(s:ℝ)^5*‖quinticValueChord u v i‖ := by
    norm_num [norm_mul,norm_pow]
  rw [hm] at hb
  exact hb.trans (by exact_mod_cast hmax)
end QuinticShapeBox
end EHP.Certificates
end
section
open Metric
namespace EHP.Certificates
inductive QuinticShapeReason where
  | order | lens (i : QuinticPair) | det (i j : QuinticPair)
  | fCap | gCap | fAll | gAll
  deriving Inhabited
namespace QuinticShapeReason
def fTest (lower upper : ℤ) : Bool :=
  decide (17^20*upper^2 < 7^20*48^4*lower^5)
def gTest (lower upper : ℤ) : Bool :=
  decide (17^30*upper^3 < 2^40*5^30*48^6*lower^5)
def check (s : ℕ) (B : QuinticShapeBox) : QuinticShapeReason → Bool
  | .order => decide (B.v.re.hi<B.u.re.lo ∨ (s:ℤ)<B.u.re.lo+B.v.re.lo)
  | .lens i => decide ((s:ℤ)^2 < (B.rootDiff s i).normSq.lo)
  | .det i j =>
    let I := (B.chordRect s i).det (B.chordRect s j)
    decide (0<I.lo ∨ I.hi<0)
  | .fCap => fTest (B.fRect s).normSq.lo (QuinticShapeBox.cap s)
  | .gCap => gTest (B.gRect s).normSq.lo (QuinticShapeBox.cap s)
  | .fAll => fTest (B.fRect s).normSq.lo (B.upper s)
  | .gAll => gTest (B.gRect s).normSq.lo (B.upper s)
private theorem lower_nonneg (I : IntRectangle) : 0≤I.normSq.lo := by
  change 0≤I.re.absLo^2+I.im.absLo^2
  positivity
private theorem fTest_sound {B : QuinticShapeBox} {s : ℕ} {u v : ℂ}
    (h : B.Contains s u v) (M : ℤ)
    (hM : (24*(s:ℝ)^5*diam (quinticShapeValues u v))^2 ≤ (M:ℝ))
    (hc : fTest (B.fRect s).normSq.lo M=true) : QuinticShapeBoundAt u v := by
  have hl := (IntRectangle.normSq_mem (QuinticShapeBox.fRect_mem h)).1
  have he : ‖(16:ℂ)*(s:ℂ)^2*quinticShapeF u v‖=16*(s:ℝ)^2*‖quinticShapeF u v‖ := by
    norm_num [norm_mul,norm_pow]
  rw [he] at hl
  have hF : (0:ℝ)≤((B.fRect s).normSq.lo:ℝ) := by exact_mod_cast lower_nonneg _
  have hi : (17:ℤ)^20*M^2<7^20*48^4*(B.fRect s).normSq.lo^5 := of_decide_eq_true hc
  have hr : (17:ℝ)^20*(M:ℝ)^2<7^20*48^4*((B.fRect s).normSq.lo:ℝ)^5 := by exact_mod_cast hi
  apply quintic_shape_bound_of_power_test _ _ _ (s:ℝ) (norm_nonneg _) (norm_nonneg _)
    diam_nonneg (Nat.cast_nonneg _) (Or.inl ?_)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hM 2) (by positivity)).trans_lt
    (hr.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hF hl 5) (by positivity)))
private theorem gTest_sound {B : QuinticShapeBox} {s : ℕ} {u v : ℂ}
    (h : B.Contains s u v) (M : ℤ)
    (hM : (24*(s:ℝ)^5*diam (quinticShapeValues u v))^2 ≤ (M:ℝ))
    (hc : gTest (B.gRect s).normSq.lo M=true) : QuinticShapeBoundAt u v := by
  have hl := (IntRectangle.normSq_mem (QuinticShapeBox.gRect_mem h)).1
  have he : ‖(32:ℂ)*(s:ℂ)^3*quinticShapeG u v‖=32*(s:ℝ)^3*‖quinticShapeG u v‖ := by
    norm_num [norm_mul,norm_pow]
  rw [he] at hl
  have hG : (0:ℝ)≤((B.gRect s).normSq.lo:ℝ) := by exact_mod_cast lower_nonneg _
  have hi : (17:ℤ)^30*M^3<2^40*5^30*48^6*(B.gRect s).normSq.lo^5 := of_decide_eq_true hc
  have hr : (17:ℝ)^30*(M:ℝ)^3<2^40*5^30*48^6*((B.gRect s).normSq.lo:ℝ)^5 := by exact_mod_cast hi
  apply quintic_shape_bound_of_power_test _ _ _ (s:ℝ) (norm_nonneg _) (norm_nonneg _)
    diam_nonneg (Nat.cast_nonneg _) (Or.inr ?_)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hM 3) (by positivity)).trans_lt
    (hr.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hG hl 5) (by positivity)))
theorem sound (s : ℕ) (B : QuinticShapeBox) (r : QuinticShapeReason) (hr : check s B r=true)
    (u v : ℂ) (h : B.Contains s u v) (H : QuinticShapeData u v)
    (ho : u.re≤v.re) (hs : u.re+v.re≤1) : QuinticShapeBoundAt u v := by
  cases r with
  | order =>
    have hu := h.1.1
    have hv := h.2.1
    simp only [IntSpan.Contains,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,
      sub_zero] at hu hv
    have h₁ := mul_le_mul_of_nonneg_left ho (Nat.cast_nonneg s : (0:ℝ)≤s)
    have h₂ := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg s : (0:ℝ)≤s)
    rcases (of_decide_eq_true hr : B.v.re.hi<B.u.re.lo ∨ (s:ℤ)<B.u.re.lo+B.v.re.lo) with o|o
    · have : (B.v.re.hi:ℝ)<B.u.re.lo := by exact_mod_cast o
      linarith only [this,hu.1,hv.2,h₁]
    · have : (s:ℝ)<(B.u.re.lo:ℝ)+B.v.re.lo := by exact_mod_cast o
      linarith only [this,hu.1,hv.1,h₂]
  | lens i =>
    exact ((not_lt_of_ge (QuinticShapeBox.rootDiff_lower h H i)) (of_decide_eq_true hr)).elim
  | det i j =>
    let I := (B.chordRect s i).det (B.chordRect s j)
    have hh := IntRectangle.det_mem (QuinticShapeBox.chordRect_mem h i)
      (QuinticShapeBox.chordRect_mem h j)
    rw [quintic_shape_parallel_chords H (24*(s:ℂ)^5) i j] at hh
    change (I.lo:ℝ)≤0 ∧ 0≤(I.hi:ℝ) at hh
    rcases (of_decide_eq_true hr : 0<I.lo ∨ I.hi<0) with o|o
    · exact ((not_lt_of_ge hh.1) (by exact_mod_cast o)).elim
    · exact ((not_lt_of_ge hh.2) (by exact_mod_cast o)).elim
  | fCap => exact fTest_sound h _ (QuinticShapeBox.diameter_le_cap H) hr
  | gCap => exact gTest_sound h _ (QuinticShapeBox.diameter_le_cap H) hr
  | fAll => exact fTest_sound h _ (QuinticShapeBox.diameter_le_upper h H) hr
  | gAll => exact gTest_sound h _ (QuinticShapeBox.diameter_le_upper h H) hr
end QuinticShapeReason
inductive QuinticShapeAxis where
  | ur | ui | vr | vi
  deriving Inhabited
namespace QuinticShapeBox
def half (I : IntSpan) (right : Bool) : IntSpan :=
  let mid := (I.lo+I.hi)/2
  if right then ⟨mid,I.hi⟩ else ⟨I.lo,mid⟩
def child (B : QuinticShapeBox) (axis : QuinticShapeAxis) (right : Bool) : QuinticShapeBox :=
  match axis with
  | .ur => { B with u.re := half B.u.re right }
  | .ui => { B with u.im := half B.u.im right }
  | .vr => { B with v.re := half B.v.re right }
  | .vi => { B with v.im := half B.v.im right }
private theorem mem_half {I : IntSpan} {x : ℝ} (h : I.Contains x) :
    (half I false).Contains x ∨ (half I true).Contains x := by
  by_cases hx : x ≤ (((I.lo+I.hi)/2:ℤ):ℝ)
  · exact Or.inl ⟨h.1,hx⟩
  · exact Or.inr ⟨le_of_not_ge hx,h.2⟩
theorem mem_child {B : QuinticShapeBox} (axis : QuinticShapeAxis) {s : ℕ} {u v : ℂ}
    (h : B.Contains s u v) : (B.child axis false).Contains s u v ∨ (B.child axis true).Contains s u v := by
  cases axis with
  | ur =>
    rcases mem_half h.1.1 with a|a
    · exact Or.inl ⟨⟨a,h.1.2⟩,h.2⟩
    · exact Or.inr ⟨⟨a,h.1.2⟩,h.2⟩
  | ui =>
    rcases mem_half h.1.2 with a|a
    · exact Or.inl ⟨⟨h.1.1,a⟩,h.2⟩
    · exact Or.inr ⟨⟨h.1.1,a⟩,h.2⟩
  | vr =>
    rcases mem_half h.2.1 with a|a
    · exact Or.inl ⟨h.1,⟨a,h.2.2⟩⟩
    · exact Or.inr ⟨h.1,⟨a,h.2.2⟩⟩
  | vi =>
    rcases mem_half h.2.2 with a|a
    · exact Or.inl ⟨h.1,⟨h.2.1,a⟩⟩
    · exact Or.inr ⟨h.1,⟨h.2.1,a⟩⟩
def Valid (s : ℕ) (B : QuinticShapeBox) : Prop :=
  ∀ u v : ℂ, B.Contains s u v → QuinticShapeData u v → u.re≤v.re → u.re+v.re≤1 →
    QuinticShapeBoundAt u v
theorem split_valid (s : ℕ) (B : QuinticShapeBox) (i : QuinticShapeAxis)
    (hl : (B.child i false).Valid s) (hr : (B.child i true).Valid s) : B.Valid s := by
  intro u v h H ho hs
  exact (B.mem_child i h).elim (fun hh => hl u v hh H ho hs) (fun hh => hr u v hh H ho hs)
end QuinticShapeBox
inductive QuinticShapeTree where
  | leaf (reason : QuinticShapeReason)
  | cut (axis : QuinticShapeAxis) (left right : QuinticShapeTree)
  deriving Inhabited
namespace QuinticShapeTree
def check (s : ℕ) (B : QuinticShapeBox) : QuinticShapeTree → Bool
  | .leaf r => r.check s B
  | .cut i l r => check s (B.child i false) l && check s (B.child i true) r
theorem sound (s : ℕ) (B : QuinticShapeBox) (t : QuinticShapeTree)
    (h : t.check s B = true) : B.Valid s := by
  induction t generalizing B with
  | leaf r => exact QuinticShapeReason.sound s B r h
  | cut i l r il ir =>
    rcases Bool.and_eq_true_iff.mp h with ⟨hl,hr⟩
    exact B.split_valid s i (il _ hl) (ir _ hr)
end QuinticShapeTree
end EHP.Certificates
end
