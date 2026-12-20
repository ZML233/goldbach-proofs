import Conjectures.Erdos.P114.M2598
open Polynomial Metric Finset
namespace EHP.Certificates.CriticalPair
def root : IntRectangle := ⟨⟨-(base:ℤ),base⟩,⟨0,base⟩⟩
def half (I : IntSpan) (right : Bool) : IntSpan :=
  let m := (I.lo+I.hi)/2
  if right then ⟨m,I.hi⟩ else ⟨I.lo,m⟩
def quadrant (I : IntRectangle) (right upper : Bool) : IntRectangle :=
  ⟨half I.re right,half I.im upper⟩
inductive Tree where
  | outside
  | leaf (w : Witness)
  | branch (sw se nw ne : Tree)
def Tree.check (n : ℕ) (M : ℕ→ℚ) (K : ℚ) (I : IntRectangle) : Tree → Bool
  | .outside => decide ((base:ℤ)^2<I.normSq.lo)
  | .leaf w => decide (Valid n M K I w)
  | .branch sw se nw ne => sw.check n M K (quadrant I false false) &&
      se.check n M K (quadrant I true false) && nw.check n M K (quadrant I false true) &&
      ne.check n M K (quadrant I true true)
def Covered (n : ℕ) (M : ℕ→ℚ) (K : ℚ) (I : IntRectangle) : Prop :=
  ∃ tree : Tree, tree.check n M K I = true
theorem covered_branch {n : ℕ} {M : ℕ→ℚ} {K : ℚ} {I : IntRectangle}
    (sw : Covered n M K (quadrant I false false)) (se : Covered n M K (quadrant I true false))
    (nw : Covered n M K (quadrant I false true)) (ne : Covered n M K (quadrant I true true)) :
    Covered n M K I := by
  obtain ⟨a,ha⟩ := sw
  obtain ⟨b,hb⟩ := se
  obtain ⟨c,hc⟩ := nw
  obtain ⟨d,hd⟩ := ne
  exact ⟨.branch a b c d,by simp only [Tree.check,ha,hb,hc,hd,Bool.and_self]⟩
noncomputable section
private theorem half_contains {I : IntSpan} {x : ℝ} (h : I.Contains x) :
    (half I false).Contains x ∨ (half I true).Contains x := by
  rcases le_total x (((I.lo+I.hi)/2:ℤ):ℝ) with hl|hr
  · exact Or.inl ⟨h.1,hl⟩
  · exact Or.inr ⟨hr,h.2⟩
private theorem root_contains {t : ℂ} (ht : ‖t‖≤1) (hp : 0≤t.im) :
    root.Contains ((base:ℂ)*t) := by
  have r := abs_le.mp ((Complex.abs_re_le_norm t).trans ht)
  have i := (le_abs_self t.im).trans ((Complex.abs_im_le_norm t).trans ht)
  change root.re.Contains (((base:ℂ)*t).re) ∧ root.im.Contains (((base:ℂ)*t).im)
  simp only [root,IntSpan.Contains,Int.cast_natCast,Int.cast_neg,Int.cast_zero,
    Complex.mul_re,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,add_zero]
  have hb : 0≤(base:ℝ) := Nat.cast_nonneg _
  constructor <;> constructor
  · simpa only [mul_neg,mul_one] using mul_le_mul_of_nonneg_left r.1 hb
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left r.2 hb
  · exact mul_nonneg hb hp
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left i hb
private theorem boundsAt_conj {n : ℕ} {M : ℕ→ℚ} {K : ℚ} {t : ℂ} (h : BoundsAt n M K (star t)) :
    BoundsAt n M K t := by
  obtain ⟨R,b,a,hr,rad,diff⟩ := h
  have ew (j : ℕ) : criticalPairDerivativeWeight n j t (star b) =
      star (criticalPairDerivativeWeight n j (star t) b) := by
    simp [criticalPairDerivativeWeight]
  have ev (j : ℕ) : criticalPairValueWeight n j t (star a) =
      star (criticalPairValueWeight n j (star t) a) := by
    simp [criticalPairValueWeight]
  refine ⟨R,star b,star a,hr,?_,?_⟩
  · simpa only [ew,norm_star] using! rad
  · simpa only [ev,norm_star] using! diff
theorem Tree.sound {n : ℕ} {M : ℕ→ℚ} {K : ℚ} (positive : ∀ j, 0≤M j)
    (tree : Tree) {I : IntRectangle} (ok : tree.check n M K I=true)
    (t : ℂ) (ht : ‖t‖≤1) (h : I.Contains ((base:ℂ)*t)) : BoundsAt n M K t := by
  induction tree generalizing I with
  | outside =>
    have out : (base:ℤ)^2<I.normSq.lo := of_decide_eq_true ok
    have out' : (base:ℝ)^2<(I.normSq.lo:ℝ) := by exact_mod_cast out
    have hm := (IntRectangle.normSq_mem h).1
    rw [norm_mul,Complex.norm_natCast] at hm
    have small : (base:ℝ)*‖t‖ ≤ base := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg base : 0≤(base:ℝ))
    exact (out'.not_ge (hm.trans (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) small 2))).elim
  | leaf w => exact valid_sound positive (of_decide_eq_true ok) t h
  | branch a b c d ia ib ic id =>
    obtain ⟨ha,hb,hc,hd⟩ := (by simpa only [Tree.check,Bool.and_eq_true,and_assoc] using ok :
      a.check n M K (quadrant I false false)=true ∧ b.check n M K (quadrant I true false)=true ∧
      c.check n M K (quadrant I false true)=true ∧ d.check n M K (quadrant I true true)=true)
    rcases half_contains h.1 with hl|hr <;> rcases half_contains h.2 with hbot|htop
    · exact ia ha ⟨hl,hbot⟩
    · exact ic hc ⟨hl,htop⟩
    · exact ib hb ⟨hr,hbot⟩
    · exact id hd ⟨hr,htop⟩
theorem diameter_of_cover {n : ℕ} {M : ℕ→ℚ} {K : ℚ} (pos : ∀ j,0≤M j)
    (cert : Covered n M K root) (p : ℂ[X]) (hp : p.Monic) (hn : 0<n) (hd : p.natDegree=n)
    (cap : ∀ j, 0<j → j<n → ‖p.coeff j‖≤(M j:ℝ)) (hK : 0≤K) :
    diam (criticalValues p)≤(K:ℝ) := by
  obtain ⟨tree,ok⟩ := cert
  apply critical_diameter_le_of_ratio_cover p hp n hn hd _ cap _ (by exact_mod_cast hK)
  intro t ht
  by_cases h : 0≤t.im
  · exact tree.sound pos ok t ht (root_contains ht h)
  · apply boundsAt_conj
    have hc : ‖star t‖≤1 := by simpa only [norm_star] using ht
    exact tree.sound pos ok (star t) hc (root_contains hc (by
      simpa only [Complex.star_def,Complex.conj_im,neg_nonneg] using (le_of_not_ge h)))
end
end EHP.Certificates.CriticalPair

/- Exact differences for the EHP critical-pair certificates of Teng Zhang, f40d41fa. -/
namespace EHP.Certificates.CriticalPair.Septic

structure Signed where
  p : ℕ
  n : ℕ

def Signed.ofInt (a : ℤ) : Signed := ⟨a.toNat, (-a).toNat⟩
def Signed.add (a b : Signed) : Signed := ⟨Nat.add a.p b.p,Nat.add a.n b.n⟩
def Signed.sub (a b : Signed) : Signed := ⟨Nat.add a.p b.n,Nat.add a.n b.p⟩
def Signed.scale (k : ℕ) (a : Signed) : Signed := ⟨Nat.mul k a.p,Nat.mul k a.n⟩
def Signed.mul (a b : Signed) : Signed :=
  ⟨Nat.add (Nat.mul a.p b.p) (Nat.mul a.n b.n),Nat.add (Nat.mul a.p b.n) (Nat.mul a.n b.p)⟩
def Signed.bot (a b : Signed) : Signed :=
  bif Nat.ble (Nat.add a.p b.n) (Nat.add a.n b.p) then a else b
def Signed.top (a b : Signed) : Signed :=
  bif Nat.ble (Nat.add a.p b.n) (Nat.add a.n b.p) then b else a
def Signed.sq (a : Signed) : ℕ :=
  Nat.mul (Nat.add (Nat.sub a.p a.n) (Nat.sub a.n a.p)) (Nat.add (Nat.sub a.p a.n) (Nat.sub a.n a.p))

structure Span where
  lo : Signed
  hi : Signed

def Span.ofSpan (a : IntSpan) : Span := ⟨.ofInt a.lo,.ofInt a.hi⟩
def Span.pt (a : Signed) : Span := ⟨a,a⟩
def Span.add (a b : Span) : Span := ⟨a.lo.add b.lo,a.hi.add b.hi⟩
def Span.sub (a b : Span) : Span := ⟨a.lo.sub b.hi,a.hi.sub b.lo⟩
def Span.scale (k : ℕ) (a : Span) : Span := ⟨.scale k a.lo,.scale k a.hi⟩
def Span.mul (a b : Span) : Span :=
  let ll := a.lo.mul b.lo
  let lh := a.lo.mul b.hi
  let hl := a.hi.mul b.lo
  let hh := a.hi.mul b.hi
  ⟨(ll.bot lh).bot (hl.bot hh),(ll.top lh).top (hl.top hh)⟩
def Span.mulPt (k : Signed) (a : Span) : Span :=
  let l := k.mul a.lo
  let h := k.mul a.hi
  ⟨l.bot h,l.top h⟩
def Span.sq (a : Span) : ℕ :=
  Signed.sq ((Signed.mk a.lo.n a.lo.p).top a.hi)

structure Rect where
  re : Span
  im : Span

def Rect.ofBox (a : IntRectangle) : Rect := ⟨.ofSpan a.re,.ofSpan a.im⟩
def Rect.pt (a : ℕ) : Rect := ⟨.pt ⟨a,0⟩, .pt ⟨0,0⟩⟩
def Rect.add (a b : Rect) : Rect := ⟨a.re.add b.re,a.im.add b.im⟩
def Rect.sub (a b : Rect) : Rect := ⟨a.re.sub b.re,a.im.sub b.im⟩
def Rect.scale (k : ℕ) (a : Rect) : Rect := ⟨.scale k a.re,.scale k a.im⟩
def Rect.mul (a b : Rect) : Rect :=
  ⟨(a.re.mul b.re).sub (a.im.mul b.im),(a.re.mul b.im).add (a.im.mul b.re)⟩
def Rect.mulPt (x y : ℤ) (a : Rect) : Rect :=
  let u := Signed.ofInt x
  let v := Signed.ofInt y
  ⟨(a.re.mulPt u).sub (a.im.mulPt v),(a.im.mulPt u).add (a.re.mulPt v)⟩
def Rect.normSq (a : Rect) : ℕ := Nat.add a.re.sq a.im.sq
def powers (I : Rect) : ℕ → Rect
  | 0 => .pt 1
  | k+1 => (powers I k).mul I
def scaled (I : Rect) (j : ℕ) : Rect := (powers I j).scale (base^(7-j))
def diff (j : ℕ) (I : Rect) (w : Witness) : Rect :=
  (.pt (base^8) : Rect).add (.mulPt w.bRe w.bIm ((scaled I j).sub (scaled I 6)))
def vals (j : ℕ) (I : Rect) (w : Witness) : Rect :=
  let P := scaled I
  ((P 0).sub (P (j+1)) |>.scale (7*base)).sub
    ((((P 0).sub (P 7)).scale base |>.add (.mulPt w.aRe w.aIm
      ((P j).sub (P 6)))).scale (j+1))

end EHP.Certificates.CriticalPair.Septic

namespace EHP.Certificates.CriticalPair.Septic

def Signed.z (a : Signed) : ℤ := (a.p:ℤ) - a.n

theorem Signed.z_ofInt (a : ℤ) : (ofInt a).z = a := by
  unfold z ofInt
  dsimp only
  omega
theorem Signed.z_add (a b : Signed) : (a.add b).z = a.z + b.z := by
  change ((↑(a.p+b.p):ℤ) - ↑(a.n+b.n)) = _
  unfold z
  omega
theorem Signed.z_sub (a b : Signed) : (a.sub b).z = a.z - b.z := by
  change ((↑(a.p+b.n):ℤ) - ↑(a.n+b.p)) = _
  unfold z
  omega
theorem Signed.z_scale (k : ℕ) (a : Signed) : (a.scale k).z = k * a.z := by
  change ((↑(k*a.p):ℤ) - ↑(k*a.n)) = _
  rw [Nat.cast_mul, Nat.cast_mul, z, mul_sub]
theorem Signed.z_mul (a b : Signed) : (a.mul b).z = a.z * b.z := by
  change ((↑(a.p*b.p+a.n*b.n):ℤ) - ↑(a.p*b.n+a.n*b.p)) = _
  unfold z
  push_cast
  ring
theorem Signed.z_bot (a b : Signed) : (a.bot b).z = min a.z b.z := by
  change (bif Nat.ble (a.p+b.n) (a.n+b.p) then a else b).z = _
  cases h : Nat.ble (a.p+b.n) (a.n+b.p)
  · change b.z = min a.z b.z
    have hn : ¬ a.p+b.n ≤ a.n+b.p := by
      intro hl
      have hh := Nat.ble_eq_true_of_le hl
      rw [h] at hh
      cases hh
    exact (min_eq_right (by unfold z; omega)).symm
  · change a.z = min a.z b.z
    exact (min_eq_left (by unfold z; simp only [Nat.ble_eq] at h; omega)).symm
theorem Signed.z_top (a b : Signed) : (a.top b).z = max a.z b.z := by
  change (bif Nat.ble (a.p+b.n) (a.n+b.p) then b else a).z = _
  cases h : Nat.ble (a.p+b.n) (a.n+b.p)
  · change a.z = max a.z b.z
    have hn : ¬ a.p+b.n ≤ a.n+b.p := by
      intro hl
      have hh := Nat.ble_eq_true_of_le hl
      rw [h] at hh
      cases hh
    exact (max_eq_left (by unfold z; omega)).symm
  · change b.z = max a.z b.z
    exact (max_eq_right (by unfold z; simp only [Nat.ble_eq] at h; omega)).symm
theorem Signed.z_neg (a : Signed) : (Signed.mk a.n a.p).z = -a.z := by
  exact (neg_sub _ _).symm
theorem Signed.z_sq (a : Signed) : (a.sq:ℤ) = a.z^2 := by
  change (↑((a.p-a.n+(a.n-a.p))*(a.p-a.n+(a.n-a.p))):ℤ) = _
  rw [Nat.cast_mul,←pow_two]
  have h : (a.p-a.n+(a.n-a.p) : ℕ) = a.z.natAbs := by unfold z; omega
  rw [h,Int.natCast_natAbs,sq_abs]

def Span.z (a : Span) : IntSpan := ⟨a.lo.z,a.hi.z⟩
theorem Span.z_ofSpan (a : IntSpan) : (ofSpan a).z = a := by
  simp only [z,ofSpan,Signed.z_ofInt]
theorem Span.z_add (a b : Span) : (a.add b).z = a.z.add b.z := by
  simp only [z,add,IntSpan.add,Signed.z_add]
theorem Span.z_sub (a b : Span) : (a.sub b).z = a.z.sub b.z := by
  simp only [z,sub,IntSpan.sub,Signed.z_sub]
theorem Span.z_scale (k : ℕ) (a : Span) : (a.scale k).z = a.z.scale k := by
  simp only [z,scale,IntSpan.scale,Signed.z_scale]
theorem Span.z_mul (a b : Span) : (a.mul b).z = a.z.mul b.z := by
  simp only [z,mul,IntSpan.mul,Signed.z_mul,Signed.z_bot,Signed.z_top]
theorem Span.z_mulPt (k : Signed) (a : Span) : (a.mulPt k).z = (IntSpan.point k.z).mul a.z := by
  simp only [z,mulPt,IntSpan.mul,IntSpan.point,Signed.z_mul,Signed.z_bot,Signed.z_top,
    min_self,max_self]
theorem Span.z_sq (a : Span) : (a.sq:ℤ) = a.z.square.hi := by
  simp only [z,sq,Signed.z_sq,Signed.z_top,Signed.z_neg,IntSpan.square,IntSpan.absHi]

def Rect.z (a : Rect) : IntRectangle := ⟨a.re.z,a.im.z⟩
theorem Rect.z_ofBox (a : IntRectangle) : (ofBox a).z = a := by
  simp only [z,ofBox,Span.z_ofSpan]
theorem Rect.z_pt (a : ℕ) : (pt a).z = IntRectangle.realPoint a := by
  simp [z,pt,Span.z,Span.pt,Signed.z,IntRectangle.realPoint,IntSpan.point]
theorem Rect.z_add (a b : Rect) : (a.add b).z = a.z.add b.z := by
  simp only [z,add,IntRectangle.add,Span.z_add]
theorem Rect.z_sub (a b : Rect) : (a.sub b).z = a.z.sub b.z := by
  simp only [z,sub,IntRectangle.sub,Span.z_sub]
theorem Rect.z_scale (k : ℕ) (a : Rect) : (a.scale k).z = a.z.scale k := by
  simp only [z,scale,IntRectangle.scale,Span.z_scale]
theorem Rect.z_mul (a b : Rect) : (a.mul b).z = a.z.mul b.z := by
  simp only [z,mul,IntRectangle.mul,Span.z_add,Span.z_sub,Span.z_mul]
theorem Rect.z_mulPt (x y : ℤ) (a : Rect) : (a.mulPt x y).z = (point x y).mul a.z := by
  simp only [z,mulPt,IntRectangle.mul,point,Span.z_add,Span.z_sub,Span.z_mulPt,Signed.z_ofInt]
theorem Rect.z_normSq (a : Rect) : a.normSq = a.z.normSq.hi.toNat := by
  have e : (a.normSq:ℤ) = a.z.normSq.hi := by
    change (↑(a.re.sq+a.im.sq):ℤ) = _
    rw [Nat.cast_add,Span.z_sq,Span.z_sq]
    rfl
  rw [←e,Int.toNat_natCast]
theorem z_powers (a : Rect) (j : ℕ) : (powers a j).z = boxPow a.z j := by
  induction j with
  | zero => simp only [powers,Rect.z_pt,boxPow,Nat.cast_one]
  | succ j ih => simp only [powers,Rect.z_mul,ih,boxPow]
theorem z_scaled (a : Rect) (j : ℕ) : (scaled a j).z = commonPower a.z 7 j := by
  simp only [scaled,Rect.z_scale,z_powers,commonPower]
theorem z_diff (j : ℕ) (a : Rect) (w : Witness) :
    (diff j a w).z = derivativeBox 7 j a.z w := by
  simp only [diff,Rect.z_add,Rect.z_pt,Rect.z_mulPt,Rect.z_sub,z_scaled,derivativeBox]
theorem z_vals (j : ℕ) (a : Rect) (w : Witness) :
    (vals j a w).z = valueBox 7 j a.z w := by
  simp only [vals,Rect.z_sub,Rect.z_scale,Rect.z_add,Rect.z_mulPt,z_scaled,valueBox]
end EHP.Certificates.CriticalPair.Septic
