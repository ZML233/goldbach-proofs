import Conjectures.Goldbach.FcxValues.XALow

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.XAOff.
-/

/-
SPDX-License-Identifier: Apache-2.0
Linear implicit differentiation with a weighted error term.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Fourfold
open OAI.NumberTheory.Beal
open LargeProfile (align cancel lift_power solve_power numer constant scaled_const)

variable {p : ℕ} [Fact p.Prime] {v q X Y S u U W : PadicAlgCl p}
    {a b c d e f h k l m n r s t w z : ℝ}


def Diff (q X U : PadicAlgCl p) (e : ℝ) : Prop :=
  ∀ j : Jet p, VBound p (j.D X - (U : ℂ_[p]) * j.D q) e

lemma Diff.mono (hx : Diff q X U e) (hl : l ≤ e) : Diff q X U l :=
  fun j => (hx j).mono hl

lemma Diff.mul_pow (i : ℕ) (hx : Diff q X U e) (hy : Diff q Y W f)
    (hX : VBound p X a) (hY : VBound p Y b) (hi : VBound p (i : PadicAlgCl p) c)
    (h₀ : l ≤ a+i*b) (h₁ : l ≤ e+i*b) (h₂ : l ≤ a+c+(↑(i-1 : ℕ):ℝ)*b+f) :
    Diff q (X*Y^i) (Y^i*U+X*i*Y^(i-1)*W) l := by
  intro j
  apply (lift_power i hX hY (hx j) (hy j) hi h₀ h₁ h₂).congr
  simp only [PadicComplex.coe_eq,map_add,map_mul,map_pow,map_natCast]
  ring

lemma Diff.mul (hx : Diff q X U e) (hy : Diff q Y W f)
    (hX : VBound p X a) (hY : VBound p Y b)
    (h₀ : l ≤ a+b) (h₁ : l ≤ e+b) (h₂ : l ≤ a+f) :
    Diff q (X*Y) (Y*U+X*W) l := by
  simpa using hx.mul_pow 1 hy hX hY (numer 1) (by simpa using h₀) (by simpa using h₁)
    (by simpa using h₂) (l:=l)

lemma Diff.solve (hx : Diff q X U e) (hy : Diff q Y W f)
    (hY : VExact p Y b) (hS : JExact S a d) (hE : X=S*Y)
    (hW : VExact p (U*Y-X*W) k)
    (h₀ : l ≤ e) (h₁ : l ≤ d+b) (h₂ : l ≤ a+f)
    (h₃ : k+t ≤ l+b) (hq : VBound p q m) : JBound q m t := by
  refine ⟨hq,fun j => ?_⟩
  have hy' : VBound p (j.D (S*Y) - (S : ℂ_[p]) * ((W : ℂ_[p]) * j.D q)) l := by
    simpa using solve_power (n:=1) hS.val.bound hY.bound (hS.der j) (hy j) (numer 1)
      (l:=l) (by simp; linarith [hS.le]) (by simpa using h₁) (by simpa using h₂)
  rw [← hE] at hy'
  have hb := (hy'.sub ((hx j).mono h₀)).mul hY.coe.bound
  refine cancel hW.coe (hb.congr ?_) h₃
  rw [hE]
  simp only [PadicComplex.coe_eq,map_mul,map_sub]
  ring

lemma Diff.self (q : PadicAlgCl p) (l : ℝ) : Diff q q 1 l := by
  intro j
  simp only [PadicComplex.coe_eq,map_one,one_mul,sub_self]
  exact VBound.zero

lemma Diff.linear (q : PadicAlgCl p) (h : VBound p q 0) : Diff q (q-1) 1 0 := by
  intro j
  simpa only [PadicComplex.coe_eq,map_one,one_mul,sub_zero] using
    ((j.proxy h).sub Jet.Proxy.one).err

lemma Diff.unit (hS : JExact S a d) : Diff q S 0 d := by
  intro j
  simp only [PadicComplex.coe_eq,map_zero,zero_mul,sub_zero]
  exact hS.der j

lemma separated (hu : VExact p u a) (ha : 0 < a)
    (h : JExact (u*(u-1)) a (a-1)) : JExact u a (a-1) := by
  have he : VExact p (u-1) 0 := by
    rw [sub_eq_add_neg,add_comm]
    exact VExact.one.neg.add_of_lt hu.bound ha
  have h' : VExact p (u-1+u) 0 := he.add_of_lt hu.bound ha
  have hm : Diff u (u*(u-1)) (u-1+u) a := by
    simpa using (Diff.self u a).mul (Diff.linear u (hu.bound.mono ha.le))
      hu.bound he.bound (l:=a) (by simp) (by simp) (by simp)
  refine ⟨hu,fun j => ?_⟩
  apply cancel h'.coe _ (show 0+(a-1) ≤ a-1 by linarith)
  simpa using (h.der j).sub ((hm j).mono (show a-1 ≤ a by linarith))

lemma const54 (j : Jet p) (h3 : VExact p (3 : PadicAlgCl p) z) :
    j.Proxy (54 : PadicAlgCl p) 0 (3*z) := by
  have k3 : VExact p ((3:ℕ) : PadicAlgCl p) z := by simpa using h3
  have he := solve_power (n:=3) (numer (p:=p) 2) k3.bound ((JBound.natCast 2).der j)
    (constant j 3).err k3.bound (l:=3*z) (by simp) (by simp) (by norm_num; linarith)
  have hv := (numer (p:=p) 2).mul (k3.bound.pow 3)
  constructor
  · norm_num at hv
    exact hv
  norm_num at he
  simpa using he

end OrderTriple.Fourfold
end

/-
SPDX-License-Identifier: Apache-2.0
Polynomial derivatives, including a shift at the long branch above three.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Fourfold
open OAI.NumberTheory.Beal
open LargeProfile (align cancel lift_power solve_power numer constant scaled_const)

variable {p : ℕ} [Fact p.Prime] {v q X Y S u U W : PadicAlgCl p}
    {a b c d e f h k l m n r s t w z : ℝ}


section
variable {K : Type*} [Field K]
def F (v : K) := v*(A v)^3
def D' (v : K) := (v+1)^3+(v-1)*3*(v+1)^2
def P' (v : K) := 4*v^3-42*v^2+48*v-14
def F' (v : K) := (A v)^3+v*3*(A v)^2
def C' (v : K) := (A v*B v)^3*4+4*v*3*(A v*B v)^2*(B v+A v*2)
def E (v : K) := (A v*B v)^2*(v+1)^2

lemma detP (v : K) : P' v*D v-P v*D' v=4*E v := by
  unfold E P' P D' D A B
  ring

lemma detF (v : K) : F' v*D v-F v*D' v=2*E v := by
  unfold E F' F D' D A B
  ring

lemma detC (v : K) : C' v*D v^2-C v*(2*D v*D' v) = -8*P v*E v*D v := by
  unfold E C' C D' D P A B
  ring

lemma relationF (v : K) : 4*F v*(F v-D v) = -C v := by
  unfold C F D A B
  ring

end

lemma Diff.jet (hv : Diff q v 1 0) (h : VBound p v 0) (j : Jet p) :
    j.Proxy v (j.D q) 0 :=
  ⟨h,by simpa only [PadicComplex.coe_eq,map_one,one_mul] using hv j⟩

lemma Diff.one_more (hv : Diff q v 1 0) (h : VBound p v 0) : Diff q (v+1) 1 0 := by
  intro j
  simpa only [PadicComplex.coe_eq,map_one,one_mul,add_zero] using
    ((hv.jet h j).add Jet.Proxy.one).err

lemma Diff.one_less (hv : Diff q v 1 0) (h : VBound p v 0) : Diff q (v-1) 1 0 := by
  intro j
  simpa only [PadicComplex.coe_eq,map_one,one_mul,sub_zero] using
    ((hv.jet h j).sub Jet.Proxy.one).err

lemma Diff.Ax (hv : Diff q v 1 0) (h : VBound p v 0) : Diff q (A v) 1 0 := by
  intro j
  simpa [A,PadicComplex.coe_eq,map_ofNat] using ((hv.jet h j).sub (constant j 2)).err

lemma Diff.Bx (hv : Diff q v 1 0) (h : VBound p v 0) : Diff q (B v) 2 0 := by
  intro j
  have hh := (((constant j 2).mul (hv.jet h j)).mono (show 0 ≤ 0+0 by simp)).sub Jet.Proxy.one
  simpa [B,PadicComplex.coe_eq,map_ofNat] using hh.err

lemma Diff.Px (hv : Diff q v 1 0) (h : VBound p v 0) : Diff q (P v) (P' v) 0 := by
  intro j
  have hj := hv.jet h j
  have hh := (hj.pow 4).mono (show 0 ≤ _ by simp)
    |>.sub (((constant j 14).mul (hj.pow 3)).mono (show 0 ≤ _ by simp))
    |>.add (((constant j 24).mul (hj.pow 2)).mono (show 0 ≤ _ by simp))
    |>.sub (((constant j 14).mul hj).mono (show 0 ≤ _ by simp))
    |>.add Jet.Proxy.one
  apply hh.err.congr
  norm_num [P,P',PadicComplex.coe_eq,map_ofNat]
  ring

lemma diff_P3 (h3 : VExact p (3 : PadicAlgCl p) z) (hb : VBound p (v+1) b)
    (hb₀ : 0 ≤ b) (hb₁ : b ≤ z) : Diff (v+1) (P v) (P' v) (3*b) := by
  intro j
  have hz : 0 ≤ z := hb₀.trans hb₁
  have hj := j.proxy hb
  have hh := (hj.pow 4).mono (show 3*b ≤ _ by push_cast; linarith)
    |>.sub (((constant j 18).mul (hj.pow 3)).mono (show 3*b ≤ _ by push_cast; linarith))
    |>.add (((scaled_const (q:=3) j 72 1 8 h3 hz (by decide)).mul (hj.pow 2)).mono (show 3*b ≤ _ by push_cast; linarith))
    |>.sub (((scaled_const (q:=3) j 108 2 4 h3 hz (by decide)).mul hj).mono (show 3*b ≤ _ by push_cast; linarith))
    |>.add ((const54 j h3).mono (by linarith))
  have he : P v = (v+1)^4-18*(v+1)^3+72*(v+1)^2-108*(v+1)+54 := by unfold P; ring
  apply hh.err.congr
  norm_num [P',he,PadicComplex.coe_eq,map_ofNat]
  ring

lemma diff_D (hx : Diff q (v-1) 1 e) (hy : Diff q (v+1) 1 f)
    (ha : VBound p (v-1) a) (hb : VBound p (v+1) b)
    (h₀ : l ≤ a+3*b) (h₁ : l ≤ e+3*b) (h₂ : l ≤ a+2*b+f) :
    Diff q (D v) (D' v) l := by
  simpa [D,D'] using hx.mul_pow 3 hy ha hb (numer 3) (l:=l)
    (by simpa using h₀) (by simpa using h₁) (by simpa using h₂)

lemma Diff.Dx (hv : Diff q v 1 0) (h : VBound p v 0) : Diff q (D v) (D' v) 0 :=
  diff_D (hv.one_less h) (hv.one_more h) (h.sub VExact.one.bound) (h.add VExact.one.bound)
    (by simp) (by simp) (by simp)

lemma diff_plus (hb : VBound p (v+1) b) (hb₀ : 0 ≤ b) : Diff (v+1) v 1 0 := by
  have hh := Diff.linear _ (hb.mono hb₀)
  simpa using hh

lemma diff_minus (ha : VBound p (v-1) a) (ha₀ : 0 ≤ a) : Diff (v-1) v 1 0 := by
  have hh := (Diff.self _ 0).one_more (ha.mono ha₀)
  simpa using hh

lemma diff_Dp (h : VBound p v 0) (hb : VBound p (v+1) b) (hb₀ : 0 ≤ b) :
    Diff (v+1) (D v) (D' v) (3*b) :=
  diff_D ((diff_plus hb hb₀).one_less h) (Diff.self _ b) (h.sub VExact.one.bound) hb
    (by linarith) (by linarith) (by linarith)

lemma diff_Dm (h : VBound p v 0) (ha : VBound p (v-1) a) (ha₀ : 0 ≤ a)
    (hb : VBound p (v+1) b) (hb₀ : 0 ≤ b) :
    Diff (v-1) (D v) (D' v) (a+2*b) :=
  diff_D (Diff.self _ a) ((diff_minus ha ha₀).one_more h) ha hb
    (by linarith) (by linarith) (by linarith)

end OrderTriple.Fourfold
end

/-
SPDX-License-Identifier: Apache-2.0
Valuations of the centre, the two poles and the two cubic factors.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Fourfold
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open LargeProfile (align cancel lift_power solve_power numer constant scaled_const)

variable {p : ℕ} [Fact p.Prime] {v q X Y S u U W : PadicAlgCl p}
    {a b c d e f h k l m n r s t w z : ℝ}


open LargeProfile (Entry val exactJet)
variable {x y : ℝ}


structure Position (v : PadicAlgCl p) (h a b r s : ℝ) : Prop where
  centre : VExact p v h
  short : VExact p (v-1) a
  long : VExact p (v+1) b
  left : VExact p (A v) r
  right : VExact p (B v) s

lemma Point.position (g : Point Y v) (u : Entry Y x y n) :
    Position v (padVal v) (padVal (v-1)) (padVal (v+1)) (padVal (A v)) (padVal (B v)) :=
  ⟨val g.nz,val g.short,val g.long,val (g.ne u.cube.val.ne).1,val (g.ne u.cube.val.ne).2⟩

lemma v4 (h2 : VExact p (2 : PadicAlgCl p) w) : VExact p (4 : PadicAlgCl p) (2*w) :=
  align (h2.pow 2) (by norm_num) (by norm_num)

lemma v8 (h2 : VExact p (2 : PadicAlgCl p) w) : VExact p (8 : PadicAlgCl p) (3*w) :=
  align (h2.pow 3) (by norm_num) (by norm_num)

lemma Point.root (g : Point Y v) : (P v/D v)^2 = 1-Y := by
  rw [div_pow,g.square,mul_div_cancel_right₀ _ (pow_ne_zero _ g.den)]

namespace Position
variable (i : Position v h a b r s)
include i

lemma den : VExact p (D v) (a+3*b) := by simpa [D] using i.short.mul (i.long.pow 3)
lemma wr : VExact p (E v) (2*(r+s)+2*b) := by
  simpa [E] using ((i.left.mul i.right).pow 2).mul (i.long.pow 2)

lemma prod (h2 : VExact p (2 : PadicAlgCl p) w) :
    VExact p (C v) (2*w+h+3*(r+s)) := by
  simpa [C] using ((v4 h2).mul i.centre).mul ((i.left.mul i.right).pow 3)

lemma equation (h2 : VExact p (2 : PadicAlgCl p) w) (u : Entry Y x y n) (g : Point Y v) :
    2*w+h+3*(r+s)=y-n+2*(a+3*b) := by
  have hx := i.prod h2
  rw [g.rel] at hx
  simpa using hx.unique (u.cube.val.mul (i.den.pow 2))

lemma valueP (u : Entry Y x y n) (g : Point Y v) :
    VExact p (P v) (a+3*b+(x-n)/2) := by
  have hh := u.square.val.mul (i.den.pow 2)
  rw [← g.square] at hh
  exact align (hh.of_pow (by decide)) rfl (by push_cast; ring)

lemma bound (hh : 0 ≤ h) : VBound p v 0 := i.centre.bound.mono hh
lemma a0 (hh : 0 ≤ h) : 0 ≤ a :=
  i.short.bound_iff.mp ((i.bound hh).sub VExact.one.bound)
lemma b0 (hh : 0 ≤ h) : 0 ≤ b :=
  i.long.bound_iff.mp ((i.bound hh).add VExact.one.bound)
lemma r0 (hh : 0 ≤ h) : 0 ≤ r :=
  i.left.bound_iff.mp ((i.bound hh).sub (by simpa using numer (p:=p) 2))
lemma s0 (hh : 0 ≤ h) : 0 ≤ s :=
  i.right.bound_iff.mp (((show VBound p (2:PadicAlgCl p) 0 by
    simpa using numer (p:=p) 2).mul (i.bound hh)).mono (by simp) |>.sub VExact.one.bound)

lemma away (hh : 0 < h) : a = 0 ∧ b = 0 ∧ s = 0 := by
  have hv := i.centre.bound
  have h₁ : VExact p (v-1) 0 := by
    rw [sub_eq_add_neg,add_comm]
    exact VExact.one.neg.add_of_lt hv hh
  have h₂ : VExact p (v+1) 0 := by
    rw [add_comm]
    exact VExact.one.add_of_lt hv hh
  have h₃ : VExact p (B v) 0 := by
    rw [B,sub_eq_add_neg,add_comm]
    apply VExact.one.neg.add_of_lt ((show VBound p (2:PadicAlgCl p) 0 by
      simpa using numer (p:=p) 2).mul hv)
    linarith
  exact ⟨i.short.unique h₁,i.long.unique h₂,i.right.unique h₃⟩

lemma smaller (h2 : VExact p (2 : PadicAlgCl p) w) (hl : h < w) : r = h :=
  i.left.unique (i.centre.sub_of_lt h2.bound hl)

lemma larger (h2 : VExact p (2 : PadicAlgCl p) w) (hl : w < h) : r = w := by
  have ht : VExact p (A v) w := by
    rw [A,sub_eq_add_neg,add_comm]
    exact h2.neg.add_of_lt i.centre.bound hl
  exact i.left.unique ht

lemma dyadic (h2 : VExact p (2 : PadicAlgCl p) 1) (hh : 0 ≤ h) : s = 0 := by
  apply i.right.unique
  rw [B,sub_eq_add_neg,add_comm]
  exact VExact.one.neg.add_of_lt (h2.mul i.centre).bound (by linarith)

lemma near (h2 : VExact p (2 : PadicAlgCl p) w) (hw : 0 ≤ w) (ha : 0 < a) :
    r=0 ∧ s=0 := by
  have h₁ : VExact p (A v) 0 := by
    rw [show A v = -1+(v-1) by unfold A; ring]
    exact VExact.one.neg.add_of_lt i.short.bound ha
  have h₂ : VExact p (B v) 0 := by
    rw [show B v = 1+2*(v-1) by unfold B; ring]
    exact VExact.one.add_of_lt (h2.mul i.short).bound (by linarith)
  exact ⟨i.left.unique h₁,i.right.unique h₂⟩

lemma branches (h2 : VExact p (2 : PadicAlgCl p) w) :
    (a=b ∧ a≤w) ∨ (a=w ∧ w≤b) ∨ (b=w ∧ w≤a) := by
  have hi : v-1+2=v+1 := by ring
  rcases lt_trichotomy a w with hl|he|hg
  · have ht := i.short.add_of_lt h2.bound hl
    rw [hi] at ht
    exact .inl ⟨ht.unique i.long,hl.le⟩
  · have ht := (i.short.bound.mono he.ge).add h2.bound
    rw [hi] at ht
    exact .inr (.inl ⟨he,i.long.bound_iff.mp ht⟩)
  have ht := h2.add_of_lt i.short.bound hg
  rw [add_comm,hi] at ht
  exact .inr (.inr ⟨i.long.unique ht,hg.le⟩)

lemma triple (h2 : VExact p (2 : PadicAlgCl p) 0)
    (h3 : VExact p (3 : PadicAlgCl p) z) :
    (b<z ∧ r=b ∧ s=b) ∨ (b=z ∧ z ≤ r ∧ z ≤ s) ∨ (z<b ∧ r=z ∧ s=z) := by
  have ha : A v = v+1-3 := by unfold A; ring
  have hb : B v = 2*(v+1)-3 := by unfold B; ring
  have hv : VExact p (2*(v+1)) b := by simpa using h2.mul i.long
  rcases lt_trichotomy b z with hl|he|hg
  · exact .inl ⟨hl,i.left.unique (ha.symm ▸ i.long.sub_of_lt h3.bound hl),
      i.right.unique (hb.symm ▸ hv.sub_of_lt h3.bound hl)⟩
  · exact .inr (.inl ⟨he,i.left.bound_iff.mp (ha.symm ▸ (i.long.bound.mono he.ge).sub h3.bound),
      i.right.bound_iff.mp (hb.symm ▸ (hv.bound.mono he.ge).sub h3.bound)⟩)
  have he₁ : VExact p (A v) z := by
    rw [ha,sub_eq_add_neg,add_comm]
    exact h3.neg.add_of_lt i.long.bound hg
  have he₂ : VExact p (B v) z := by
    rw [hb,sub_eq_add_neg,add_comm]
    exact h3.neg.add_of_lt hv.bound hg
  exact .inr (.inr ⟨hg,i.left.unique he₁,i.right.unique he₂⟩)

end Position

end OrderTriple.Fourfold
end

/-
SPDX-License-Identifier: Apache-2.0
Three differential equations for the square root, the cube parameter and the dyadic quotient.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Fourfold
open OAI.NumberTheory.Beal
open LargeProfile (align cancel lift_power solve_power numer constant scaled_const)

variable {p : ℕ} [Fact p.Prime] {v q X Y S u U W : PadicAlgCl p}
    {a b c d e f h k l m n r s t w z : ℝ}


open LargeProfile (Entry val exactJet)
variable {x y : ℝ}


namespace Position
variable (i : Position v h a b r s)
include i

lemma detPval (h2 : VExact p (2 : PadicAlgCl p) w) :
    VExact p (P' v*D v-P v*D' v) (2*w+(2*(r+s)+2*b)) := by
  rw [detP]
  exact (v4 h2).mul i.wr

lemma solve_square (h2 : VExact p (2 : PadicAlgCl p) w) (u : Entry Y x y n)
    (g : Point Y v) (hP : Diff q (P v) (P' v) e) (hD : Diff q (D v) (D' v) f)
    (h₀ : l ≤ e) (h₁ : l ≤ (x-n)/2-LargeProfile.toll (x-n)-w+(a+3*b))
    (h₂ : l ≤ (x-n)/2+f)
    (h₃ : 2*w+(2*(r+s)+2*b)+t ≤ l+(a+3*b)) (hq : VBound p q m) : JBound q m t :=
  hP.solve hD i.den (u.square_root g.root h2 le_rfl)
    (div_mul_cancel₀ _ g.den).symm (i.detPval h2) h₀ h₁ h₂ h₃ hq

lemma solve_inverse (h2 : VExact p (2 : PadicAlgCl p) w) (u : Entry Y x y n)
    (g : Point Y v) (hP : Diff q (P v) (P' v) e) (hD : Diff q (D v) (D' v) f)
    (h₀ : l ≤ f) (h₁ : l ≤ a+3*b-1-w) (h₂ : l ≤ -(x-n)/2+e)
    (h₃ : 2*w+(2*(r+s)+2*b)+t ≤ l+(a+3*b+(x-n)/2)) (hq : VBound p q m) :
    JBound q m t := by
  have hS := u.square_root g.root h2 (f:=(x-n)/2-(1+w))
    (by unfold LargeProfile.toll; split <;> linarith)
  have he : D v = (P v/D v)⁻¹ * P v := by
    rw [inv_div,div_mul_cancel₀ _ (i.valueP u g).ne]
  have hv := (i.detPval h2).neg
  rw [neg_sub,mul_comm (P v),mul_comm (P' v)] at hv
  exact hD.solve hP (i.valueP u g) hS.inv_loss he hv h₀ (by linarith only [h₁])
    (by linarith only [h₂]) h₃ hq

lemma diff_C (h3 : VExact p (3 : PadicAlgCl p) z)
    (hv : Diff q v 1 h) (hh : 0 ≤ h) (hl : c ≤ r) (hr : c ≤ s)
    (h₀ : l ≤ h+3*(r+s)) (h₁ : l ≤ h+z+2*(r+s)+c) :
    Diff q (C v) (C' v) l := by
  have h0 := hv.mono hh
  have hx : Diff q (4*v) 4 h := by
    intro j
    have hj : j.Proxy v (j.D q) h :=
      ⟨i.centre.bound,by simpa only [PadicComplex.coe_eq,map_one,one_mul] using hv j⟩
    simpa [PadicComplex.coe_eq,map_ofNat] using ((constant j 4).mul hj).err
  have h4 : VBound p (4*v) h := by
    simpa using (numer 4).mul i.centre.bound
  have hq : Diff q (A v*B v) (B v+A v*2) c := by
    simpa using (h0.Ax (i.bound hh)).mul (h0.Bx (i.bound hh))
      i.left.bound i.right.bound (l:=c)
      (by linarith [i.s0 hh]) (by linarith) (by linarith)
  simpa [C,C'] using hx.mul_pow 3 hq h4 (i.left.mul i.right).bound
    (show VBound p ((3:ℕ):PadicAlgCl p) z by simpa using h3.bound) (l:=l)
    (by simpa using h₀) (by simpa using h₀) (by simpa using h₁)

lemma solve_cube (h2 : VExact p (2 : PadicAlgCl p) w) (u : Entry Y x y n)
    (g : Point Y v) (hC : Diff q (C v) (C' v) e) (hD : Diff q (D v) (D' v) f)
    (hf : f ≤ a+3*b)
    (h₀ : l ≤ e) (h₁ : l ≤ y-n-1+2*(a+3*b)) (h₂ : l ≤ y-n+(f+(a+3*b)))
    (h₃ : 3*w+(x-n)/2+(2*(r+s)+2*b)+t ≤ l) (hq : VBound p q m) :
    JBound q m t := by
  have hy : Diff q (D v^2) (2*D v*D' v) (f+(a+3*b)) := by
    have hh := hD.mul hD i.den.bound i.den.bound (l:=f+(a+3*b))
      (by linarith) le_rfl (by linarith)
    rwa [sq,show 2*D v*D' v=D v*D' v+D v*D' v by ring]
  have hv := (((v8 h2).neg.mul (i.valueP u g)).mul i.wr).mul i.den
  rw [← detC] at hv
  exact hC.solve hy (i.den.pow 2) u.ratY g.rel hv h₀ (by push_cast; linarith only [h₁])
    h₂ (by push_cast; linarith only [h₃]) hq

lemma solve_F (h2 : VExact p (2 : PadicAlgCl p) 1)
    (hS : JExact (F v/D v) (h+3*r) (h+3*r-1)) (hh : 0 ≤ h) (hs : s=0)
    (ha : a = 0) (hb : b = 0)
    (h₀ : l ≤ h+2*r) (h₁ : l ≤ h+3*r-1) (h₂ : 1+2*r+t ≤ l) :
    JExact v h t := by
  have hF : Diff v (F v) (F' v) (h+2*r) := by
    simpa [F,F'] using (Diff.self v h).mul_pow 3 ((Diff.self v 0).Ax (i.bound hh))
      i.centre.bound i.left.bound (numer 3) (l:=h+2*r)
      (by push_cast; linarith [i.r0 hh]) (by push_cast; linarith [i.r0 hh]) (by simp)
  have hv := h2.mul i.wr
  rw [← detF] at hv
  exact (hF.solve ((Diff.self v 0).Dx (i.bound hh)) i.den hS (div_mul_cancel₀ _ i.den.ne).symm
    hv h₀ (by linarith) (by linarith) (by linarith) i.centre.bound).exact i.centre

lemma jetF (h2 : VExact p (2 : PadicAlgCl p) 1) (u : Entry Y x y n) (g : Point Y v)
    (ha : a = 0) (hb : b = 0) (hs : s = 0) (hn : n = 0) (hy : 3 ≤ y) :
    JExact (F v/D v) (h+3*r) (h+3*r-1) := by
  have hm : h+3*r=y-2 := by linarith [i.equation h2 u g]
  have hS : VExact p (F v/D v) (h+3*r) := by
    simpa [F,ha,hb] using (i.centre.mul (i.left.pow 3)).div i.den
  have he : F v/D v*(F v/D v-1) = -Y/4 := by
    have hh := relationF v
    rw [g.rel] at hh
    field_simp [g.den]
    linear_combination hh
  refine separated hS (by linarith) ?_
  rw [he]
  have hv : JExact (4 : PadicAlgCl p) 2 (2-1) := by
    have hu := ((JBound.natCast 2).exact (show VExact p ((2:ℕ):PadicAlgCl p) 1 by simpa using h2))
    have hz := (show JExact ((2:ℕ):PadicAlgCl p) 1 (1-1) by simpa using hu).pow_loss 2
    norm_num at hz ⊢
    exact hz
  exact exactJet (u.ratY.neg.div_loss hv) rfl (by linarith) (by linarith)

end Position

end OrderTriple.Fourfold
end

/-
SPDX-License-Identifier: Apache-2.0
The two branches above primes dividing the high power.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Fourfold
open OAI.NumberTheory.Beal
open LargeProfile (align cancel lift_power solve_power numer constant scaled_const)

variable {p : ℕ} [Fact p.Prime] {v q X Y S u U W : PadicAlgCl p}
    {a b c d e f h k l m n r s t w z : ℝ}


open LargeProfile (Entry val exactJet)
variable {x y : ℝ}


namespace Position
variable (i : Position v h a b r s)
include i

variable (u₀ : Entry Y x y n) (g : Point Y v)
include u₀ g

lemma nonpositive (h2 : VExact p (2 : PadicAlgCl p) w) (hw : 0 ≤ w)
    (hn : 0 < n) : h ≤ 0 := by
  by_contra! hh
  obtain ⟨ha,hb,hs⟩ := i.away hh
  have hy := (u₀.at_n hn).2
  linarith [i.equation h2 u₀ g,i.r0 hh.le]

lemma high_unit (h2 : VExact p (2 : PadicAlgCl p) w) (hw : 0 ≤ w)
    (hn : 0 < n) : h = 0 := by
  have j := g.inv.position u₀
  have he := j.centre.unique i.centre.inv
  linarith only [i.nonpositive u₀ g h2 hw hn,j.nonpositive u₀ g.inv h2 hw hn,he]

lemma short_high (h2 : VExact p (2 : PadicAlgCl p) w) (hw : 0 ≤ w)
    (h₁ : w ≤ 1) (hn : 0 < n) (hb : b=w) :
    a=n/2-2*w ∧ JBound (v-1) a (a-1-w) := by
  have hh := i.high_unit u₀ g h2 hw hn
  obtain ⟨hx,hy⟩ := u₀.at_n hn
  have he := i.equation h2 u₀ g
  have hi := u₀.high hn
  have h₀ : 0 < a := by linarith [i.r0 hh.ge,i.s0 hh.ge]
  obtain ⟨hr,hs⟩ := i.near h2 hw h₀
  have ha : a=n/2-2*w := by linarith
  have hP := (diff_minus i.short.bound h₀.le).Px (i.bound hh.ge)
  have hD := diff_Dm (i.bound hh.ge) i.short.bound h₀.le i.long.bound (i.b0 hh.ge)
  exact ⟨ha,i.solve_inverse h2 u₀ g hP hD (l:=a+3*b-1-w)
    (by linarith) le_rfl (by linarith) (by linarith) i.short.bound⟩

lemma long_high (h2 : VExact p (2 : PadicAlgCl p) w)
    (h3 : VExact p (3 : PadicAlgCl p) z) (hwz : (w=0 ∧ 0 ≤ z ∧ z ≤ 1) ∨ (w=1 ∧ z=0))
    (hn : 0 < n) (ha : a=w) :
    b=n/6+z ∧ JBound (v+1) b (b-1-w-z) := by
  have hw : 0 ≤ w := by rcases hwz with ⟨_,_⟩|⟨_,_⟩ <;> linarith
  have hz : 0 ≤ z := by rcases hwz with ⟨_,_,_⟩|⟨_,_⟩ <;> linarith
  have hh := i.high_unit u₀ g h2 hw hn
  obtain ⟨hx,hy⟩ := u₀.at_n hn
  have he := i.equation h2 u₀ g
  have hi := u₀.high hn
  have h₀ : 11/6 ≤ b := by linarith [i.r0 hh.ge,i.s0 hh.ge]
  have h₁ : z < b := by rcases hwz with ⟨_,_,_⟩|⟨_,_⟩ <;> linarith
  have hrs : r=z ∧ s=z := by
    rcases hwz with ⟨hw',_,_⟩|⟨hw',hz'⟩
    · rcases i.triple (hw' ▸ h2) h3 with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;>
        constructor <;> linarith
    obtain ⟨hr,hs⟩ := i.near h2 hw (by linarith)
    constructor <;> linarith
  obtain ⟨hr,hs⟩ := hrs
  have hb : b=n/6+z := by linarith
  have hP := diff_P3 h3 (i.long.bound.mono h₁.le) hz le_rfl
  have hD := diff_Dp (i.bound hh.ge) i.long.bound (by linarith)
  exact ⟨hb,i.solve_inverse h2 u₀ g hP hD (l:=a+3*b-1-w)
    (by linarith) le_rfl (by linarith) (by linarith) i.long.bound⟩

lemma active (h2 : VExact p (2 : PadicAlgCl p) w)
    (h3 : VExact p (3 : PadicAlgCl p) z) (hwz : (w=0 ∧ 0 ≤ z ∧ z ≤ 1) ∨ (w=1 ∧ z=0))
    (hn : 0 < n) :
    h=0 ∧ ((a=n/2-2*w ∧ JBound (v-1) a (a-1-w)) ∨
      (a=w ∧ b=n/6+z ∧ JBound (v+1) b (b-1-w-z))) := by
  have hw : 0 ≤ w := by rcases hwz with ⟨_,_⟩|⟨_,_⟩ <;> linarith
  have h₁ : w ≤ 1 := by rcases hwz with ⟨_,_⟩|⟨_,_⟩ <;> linarith
  have hh := i.high_unit u₀ g h2 hw hn
  refine ⟨hh,?_⟩
  rcases i.branches h2 with ⟨he,ha⟩|⟨ha,_⟩|⟨hb,_⟩
  · linarith [i.equation h2 u₀ g,(u₀.at_n hn).2,u₀.high hn,i.r0 hh.ge,i.s0 hh.ge]
  · exact .inr ⟨ha,i.long_high u₀ g h2 h3 hwz hn ha⟩
  exact .inl (i.short_high u₀ g h2 hw h₁ hn hb)

end Position

end OrderTriple.Fourfold
end

/-
SPDX-License-Identifier: Apache-2.0
The integral and nonunit cases outside the high power.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Fourfold
open OAI.NumberTheory.Beal
open LargeProfile (align cancel lift_power solve_power numer constant scaled_const)

variable {p : ℕ} [Fact p.Prime] {v q X Y S u U W : PadicAlgCl p}
    {a b c d e f h k l m n r s t w z : ℝ}


open LargeProfile (Entry val exactJet)
variable {x y : ℝ}


namespace Position
variable (i : Position v h a b r s)
include i

variable (u₀ : Entry Y x y n) (g : Point Y v)
include u₀ g
lemma away_odd (h2 : VExact p (2 : PadicAlgCl p) 0)
    (h3 : VExact p (3 : PadicAlgCl p) z) (hz : 0 ≤ z) (hh : 0 < h) :
    n = 0 ∧ 3 ≤ y ∧ a = 0 ∧ JExact v h (h-h/3) := by
  obtain ⟨ha,hb,hs⟩ := i.away hh
  have hr := i.larger h2 hh
  have he := i.equation h2 u₀ g
  have hy := u₀.y3 (by linarith [u₀.n0])
  obtain ⟨hx,hn⟩ := u₀.at_y (by linarith)
  refine ⟨hn,hy,ha,?_⟩
  have hC := i.diff_C h3 (Diff.self v h) hh.le (c:=0) (by linarith)
    (by linarith) (l:=h-1) (by linarith) (by linarith)
  refine (i.solve_cube h2 u₀ g hC ((Diff.self v 0).Dx (i.bound hh.le)) ?_
    (l:=h-1) le_rfl ?_ ?_ ?_ i.centre.bound).exact i.centre
  all_goals linarith

lemma away_two (h2 : VExact p (2 : PadicAlgCl p) 1) (hh : 0 < h) :
    n = 0 ∧ 3 ≤ y ∧ a = 0 ∧ JExact v h (h-(5/3+h/3)) := by
  obtain ⟨ha,hb,hs⟩ := i.away hh
  have he := i.equation h2 u₀ g
  have hr := i.r0 hh.le
  have hy := u₀.y3 (by linarith [u₀.n0])
  have hn := (u₀.at_y (by linarith)).2
  have hj := i.jetF h2 u₀ g ha hb hs hn hy
  refine ⟨hn,hy,ha,?_⟩
  rcases lt_or_ge h 1 with hl|hl
  · have h₁ := i.smaller h2 hl
    have hy3 : y=3 := by rcases u₀.sy with hu|hu|hu|hu <;> linarith
    exact i.solve_F h2 hj hh.le hs ha hb (l:=0) (by linarith) (by linarith) (by linarith)
  have h₁ : 1 ≤ r := i.left.bound_iff.mp ((i.centre.bound.mono hl).sub h2.bound)
  exact i.solve_F h2 hj hh.le hs ha hb (l:=h+2*r) le_rfl (by linarith) (by linarith)

lemma at_unit_odd (h2 : VExact p (2 : PadicAlgCl p) 0)
    (h3 : VExact p (3 : PadicAlgCl p) z) (_hz : 0 ≤ z)
    (hh : h = 0) (hn : n=0) : a = 0 ∧ b ≤ z ∧ b ≤ r ∧ b ≤ s := by
  have ha₀ := i.a0 hh.ge
  have hb₀ := i.b0 hh.ge
  have he := i.equation h2 u₀ g
  have hy := u₀.y0
  have ha : a = 0 := by
    by_contra! hne
    have hap := ha₀.lt_of_ne hne.symm
    obtain ⟨hr,hs⟩ := i.near h2 le_rfl (by linarith)
    linarith
  refine ⟨ha,?_⟩
  rcases i.triple h2 h3 with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;>
    constructor <;> first | linarith | constructor <;> linarith

lemma ordinary_square (h2 : VExact p (2 : PadicAlgCl p) 0)
    (h3 : VExact p (3 : PadicAlgCl p) z) (hh : h = 0) (hn : n = 0)
    (ha : a = 0) (hb : b ≤ z) (hy : y=0) : JBound (v+1) 0 0 := by
  have h₀ := i.b0 hh.ge
  have he := i.equation h2 u₀ g
  have hx : 0 ≤ (x-n)/2 - LargeProfile.toll (x-n) := by
    unfold LargeProfile.toll
    split
    · linarith [u₀.x0]
    next h => linarith [u₀.x2 (u₀.x0.lt_of_ne (fun e => h (by linarith)))]
  have hP := diff_P3 h3 i.long.bound h₀ hb
  have hD := diff_Dp (i.bound hh.ge) i.long.bound h₀
  exact i.solve_square h2 u₀ g hP hD (l:=3*b) le_rfl
    (by linarith) (by linarith [u₀.x0]) (by linarith) (i.long.bound.mono h₀)

lemma ordinary_cube (h2 : VExact p (2 : PadicAlgCl p) 0)
    (h3 : VExact p (3 : PadicAlgCl p) z) (hh : h = 0) (hn : n=0)
    (ha : a = 0) (hb : b ≤ z) (hr : b ≤ r) (hs : b ≤ s) (hy : 0 < y) :
    JBound (v+1) 0 0 := by
  have h₀ := i.b0 hh.ge
  have he := i.equation h2 u₀ g
  have hx := (u₀.at_y hy).1
  have hy' := u₀.y3 hy
  have hp := diff_plus i.long.bound h₀
  have hC := i.diff_C h3 (hp.mono hh.le) hh.ge hr hs
    (l:=2*(r+s)+2*b) (by linarith) (by linarith)
  have hD := diff_Dp (i.bound hh.ge) i.long.bound h₀
  exact i.solve_cube h2 u₀ g hC hD (by linarith) le_rfl (by linarith)
    (by linarith) (by linarith) (i.long.bound.mono h₀)

lemma unit_odd (h2 : VExact p (2 : PadicAlgCl p) 0)
    (h3 : VExact p (3 : PadicAlgCl p) z) (hz : 0 ≤ z) (hh : h = 0) (hn : n=0) :
    a = 0 ∧ JExact v 0 0 := by
  obtain ⟨ha,hb,hr,hs⟩ := i.at_unit_odd u₀ g h2 h3 hz hh hn
  have hj : JBound (v+1) 0 0 := by
    rcases u₀.y0.eq_or_lt with hy|hy
    · exact i.ordinary_square u₀ g h2 h3 hh hn ha hb hy.symm
    exact i.ordinary_cube u₀ g h2 h3 hh hn ha hb hr hs hy
  have hu : JBound v 0 0 := by simpa using hj.sub_min JExact.one.bound
  exact ⟨ha,hu.exact (hh ▸ i.centre)⟩

lemma unit_two (h2 : VExact p (2 : PadicAlgCl p) 1) (hh : h=0) (hn : n=0) :
    y=0 ∧ a=1/4 ∧ JExact v 0 (-(3/2)) := by
  have hr := i.smaller h2 (by linarith)
  have hs := i.dyadic h2 hh.ge
  have he := i.equation h2 u₀ g
  have h₀ := i.a0 hh.ge
  have h₁ := i.b0 hh.ge
  have hy : y=0 := by
    by_contra! hne
    linarith [u₀.y3 (u₀.y0.lt_of_ne hne.symm)]
  have hab : a=1/4 ∧ b=1/4 := by
    rcases i.branches h2 with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> constructor <;> linarith
  have hx : 0 ≤ (x-n)/2 - LargeProfile.toll (x-n) := by
    unfold LargeProfile.toll
    split
    · linarith [u₀.x0]
    next h => linarith [u₀.x2 (u₀.x0.lt_of_ne (fun e => h (by linarith)))]
  have hP := (Diff.self v 0).Px (i.bound hh.ge)
  have hD := (Diff.self v 0).Dx (i.bound hh.ge)
  refine ⟨hy,hab.1,?_⟩
  have hj : JBound v 0 (-(3/2)) := i.solve_square h2 u₀ g hP hD (l:=0) le_rfl
    (by linarith) (by linarith [u₀.x0]) (by linarith [hab.2]) (i.bound hh.ge)
  exact hj.exact (hh ▸ i.centre)

end Position

end OrderTriple.Fourfold
end
