import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Height

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
The degree-24 cover at exceptional primes.
Adapted from the D24 proof of Erdős 366, modules Cover and Charts.
-/
noncomputable section
namespace Neighbours
open Real Finset OrderTriple OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape
open SquareProfile (val align toll numer threes)

/-- At an exceptional prime allow a first order zero of the left
member and a second order zero of the right member. -/
structure Entry137 {p : ℕ} [Fact p.Prime] (y : PadicAlgCl p) (x m : ℝ) : Prop where
  square : JExact (1-y) x (x-toll x)
  cube : JExact y m (m-toll m)
  m0 : 0 ≤ m

variable {p : ℕ} [Fact p.Prime] {y t u : PadicAlgCl p} {x m a b d w z k : ℝ}

lemma Entry137.ratY (e : Entry137 y x m) : JExact y m (m-1) := by
  apply e.cube.mono
  unfold toll
  split <;> linarith

lemma orders137 (e : Entry137 y x m) (h : Root y t) :
    Order t (padVal t) (padVal (t-1)) (padVal (t-9)) :=
  ⟨val h.nz,val (h.neqs e.cube.val.ne).1,val (h.neqs e.cube.val.ne).2⟩

lemma Order.short_rel (o : Order t d a b) (e : Entry137 y x m) (h : Root y t)
    (hw : VExact p (2 : PadicAlgCl p) w) : a+3*b = 6*w+m+3*d := by
  have hv := o.one.mul (o.nine.pow 3)
  rw [h.mul] at hv
  simpa using hv.unique (((v64 hw).mul e.cube.val).mul (o.root.pow 3)).neg

lemma Order.short_H (o : Order t d a b) (e : Entry137 y x m) (h : Root y t)
    (hw : VExact p (2 : PadicAlgCl p) w) :
    VExact p (Neighbours.H t) ((6*w+x+3*d)/2) := by
  have hv := ((v64 hw).mul e.square.val).mul (o.root.pow 3)
  rw [← h.square] at hv
  simpa using hv.of_pow (by decide)

lemma Order.short_d0 (o : Order t d a b) (e : Entry137 y x m) (h : Root y t) : 0 ≤ d := by
  by_contra! hn
  have ha := o.one.unique (o.root.sub_of_lt VExact.one.bound hn)
  have hb := o.nine.unique (o.root.sub_of_lt
    (show VBound p (9 : PadicAlgCl p) 0 by simpa using numer (p:=p) 9) hn)
  have hh := o.short_rel e h VExact.two
  split at hh <;> linarith [e.m0]

lemma Order.short_cap (o : Order t d a b) (e : Entry137 y x m) (h : Root y t)
    (hz : VExact p (3 : PadicAlgCl p) z) (hz' : 0 ≤ z) : d ≤ 2*z := by
  by_contra! hn
  have ha := o.aUnit (by linarith)
  have hb := o.over hz hn
  have hh := o.short_rel e h VExact.two
  split at hh <;> linarith [e.m0]

lemma Order.short_unit (o : Order t d a b) (e : Entry137 y x m) (h : Root y t)
    (hp : p ≠ 3) : d = 0 := by
  have hv : VExact p (3 : PadicAlgCl p) 0 := by simpa [hp] using threes (p:=p)
  linarith [o.short_cap e h hv le_rfl, o.short_d0 e h]

lemma Order.short_large (o : Order t d a b) (e : Entry137 y x m) (h : Root y t)
    (hp : 5 ≤ p) : d = 0 ∧ ((a = m ∧ b = 0) ∨ (a = 0 ∧ b = m/3)) := by
  have h2 := twoOdd (by omega : p ≠ 2)
  have hd := o.short_unit e h (by omega)
  have h₁ := o.short_rel e h h2
  refine ⟨hd,?_⟩
  have ha := o.a0 (by linarith)
  rcases o.apart h2 with v|v|v
  · exact .inl ⟨by linarith [v.1,v.2],by linarith [v.1,v.2]⟩
  · exact .inr ⟨by linarith [v.1],by linarith [v.1]⟩
  exact .inl ⟨by linarith [v.1],by linarith [v.1]⟩

lemma Order.short_lowTwo (o : Order t d a b) (e : Entry137 y x m) (h : Root y t)
    (hp : p = 2) (hm : m ≤ 6) : d = 0 ∧ a = (6+m)/4 ∧ b = (6+m)/4 := by
  have hd := o.short_unit e h (by omega)
  have h₁ := o.short_rel e h (twoAt hp)
  refine ⟨hd,?_⟩
  rcases o.apart (twoAt hp) with v|v|v
  · constructor <;> linarith [v.1]
  all_goals linarith [v.1,v.2]

lemma Order.short_three_core (o : Order t d a b) (e : Entry137 y x m) (h : Root y t)
    (hp : p = 3) :
    (d < 3/2 → x = d) ∧ (3/2 < d → x = 6-3*d) ∧ (d = 3/2 → 3/2 ≤ x) := by
  have h2 := twoOdd (by omega : p ≠ 2)
  have h3 := threeAt hp
  have hv := o.short_H e h h2
  have h₁ : VExact p (t^2) (2*d) := by simpa using o.root.pow 2
  have h₂ : VExact p (18*t) (2+d) := by
    apply align ((h2.mul (v9 h3)).mul o.root) <;> norm_num
  have h₃ : VExact p (27:PadicAlgCl p) 3 := by
    apply align (h3.pow 3) <;> norm_num
  refine ⟨fun hl => ?_,fun hl => ?_,fun hl => ?_⟩
  · have he := (h₁.add_of_lt h₂.bound (by linarith)).sub_of_lt h₃.bound (by linarith)
    linarith [hv.unique he]
  · have he := h₃.neg.add_of_lt (h₁.bound.add_min h₂.bound) (lt_min (by linarith) (by linarith))
    rw [add_comm,← sub_eq_add_neg] at he
    linarith [hv.unique he]
  have hs : VBound p (Neighbours.H t) 3 :=
    ((h₁.bound.mono (by linarith)).add (h₂.bound.mono (by linarith))).sub h₃.bound
  linarith [hv.bound_iff.mp hs]

lemma Order.short_threeY (o : Order t d a b) (e : Entry137 y x m) (h : Root y t)
    (hp : p = 3) (hx : x = 0) :
    (d = 0 ∧ a = m ∧ b = 0) ∨ (d = 2 ∧ a = 0 ∧ b = 2+m/3) := by
  obtain ⟨h₁,h₂,h₃⟩ := o.short_three_core e h hp
  have hh := o.short_rel e h (twoOdd (by omega))
  rcases lt_trichotomy d (3/2) with h|h|h
  · have hd := h₁ h
    have hb := o.under (threeAt hp) (by linarith)
    left; exact ⟨by linarith, by linarith, by linarith⟩
  · linarith [h₃ h]
  have hd := h₂ h
  have ha := o.aUnit (by linarith)
  right; exact ⟨by linarith,ha,by linarith⟩

end Neighbours
end

/-
First jet estimates above the two new orders.
Adapted from the D24 cover for Erdős 366.
At an order-one zero over three the two root orders are 1 and 5/3.
-/
noncomputable section
namespace Neighbours
open Real Finset OrderTriple OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape
open SquareProfile (val align toll numer threes)
variable {p : ℕ} [Fact p.Prime] {w y t u : PadicAlgCl p} {x m a b d z k : ℝ}
lemma amTwoA (o : Order t 0 m 0) (e : Entry137 y 0 m) (h : Root y t)
    (hp : p ≠ 2) : JExact (t-1) m (m-1) := by
  have hw := twoOdd hp
  have hz := threes (p:=p)
  have hs : (0:ℝ) ≤ if p = 3 then 1 else 0 := by split <;> norm_num
  have hu := (sixtyFour hw (by norm_num) e.ratY).neg
  have he : (t-1)*(t-9)^3 = -(64*y)*t^3 := by rw [h.mul,neg_mul]
  refine ⟨o.one,fun j => ?_⟩
  apply implicit_cube o hz (o.short_H e h hw) hu he (j.proxy o.one.bound)
    (AtoB j o.one.bound hw le_rfl e.m0 (by norm_num)) (fromA j o.one.bound e.m0)
    (l:=m-1) <;> linarith

lemma amTwoEven (o : Order t 0 a b) (e : Entry137 y 0 m) (h : Root y t)
    (hp : p = 2) (ha : 2 ≤ a) :
    JExact (t-1) a (a+min b 3-4) := by
  have hw := twoAt hp
  have hz : VExact p (3:PadicAlgCl p) 0 := by simpa [hp] using threes (p:=p)
  have hu := (sixtyFour hw le_rfl e.ratY).neg
  have he : (t-1)*(t-9)^3 = -(64*y)*t^3 := by rw [h.mul,neg_mul]
  have hf := o.short_rel e h hw
  have h₁ : min b 3 ≤ b := min_le_left _ _
  have h₂ : min b 3 ≤ 3 := min_le_right _ _
  refine ⟨o.one,fun j => ?_⟩
  apply implicit_cube o hz (o.short_H e h hw) hu he (j.proxy o.one.bound)
    (AtoB j o.one.bound hw (by norm_num) ha (by norm_num))
    (fromA j o.one.bound (by linarith)) (l:=a+2*b+min b 3-1) <;> linarith

lemma amTwoB (o : Order t (2*z) 0 (2*z+m/3)) (e : Entry137 y 0 m) (h : Root y t)
    (hm : m = 2) (hp : p ≠ 2) (hz : VExact p (3:PadicAlgCl p) z) (hz0 : 0 ≤ z) :
    JExact t (2*z) (z-1/3) := by
  have hw := twoOdd hp
  have hn : (0:ℝ) ≤ toll m := by unfold toll; split <;> norm_num
  have hh : toll m ≤ 1 := by unfold toll; split <;> linarith
  have hv := e.m0
  have hu := (sixtyFour hw hn e.cube).neg
  have he : (t-1)*(t-9)^3 = -(64*y)*t^3 := by rw [h.mul,neg_mul]
  refine ⟨o.root,fun j => ?_⟩
  apply implicit_cube o hz (o.short_H e h hw) hu he
    (toA j (j.proxy o.root.bound) (by linarith))
    (toB j o.root.bound hz hz0 (l:=z) (by linarith) le_rfl) (j.proxy o.root.bound)
    (l:=6*z+1) <;> linarith

private lemma jetSmall {c l : ℝ} (j : Jet p) (ht : VBound p t d)
    (h₁ : j.Proxy (18:PadicAlgCl p) 0 c) (h₂ : j.Proxy (27:PadicAlgCl p) 0 l)
    (hl : l ≤ 2*d) (hl' : l ≤ c+d) :
    j.Proxy (H t) ((↑(2*t+18:PadicAlgCl p))*j.D t) l := by
  have hh := j.proxy ht
  have he := (((hh.pow 2).mono (show l ≤ _ by simpa using hl)).add
    ((h₁.mul hh).mono hl')).sub h₂
  unfold H
  convert he using 1
  norm_num [PadicComplex.coe_eq,map_ofNat]
  ring

lemma axThree (o : Order t d 0 d) (e : Entry137 y 1 0) (h : Root y t)
    (hp : p = 3) (hd : 1 ≤ d) (hd' : d ≤ 5/3) :
    JExact t d ((d-1)/2) := by
  have hw := twoOdd (by omega : p ≠ 2)
  have hz := threeAt hp
  have hs := sixtyFour hw (show (0:ℝ) ≤ 1 by norm_num)
    (e.square.mono (show (1:ℝ)-1 ≤ _ by unfold toll; split <;> linarith))
  refine ⟨o.root,fun j => ?_⟩
  have hj := jetSmall (c:=1) (l:=2) j o.root.bound
    (by simpa using SquareProfile.scaled_const (q:=3) j 18 1 2 (by simpa using threeAt hp) (by norm_num : (0:ℝ) ≤ 1) (by decide))
    ((scaleCube j hp).mono (by norm_num)) (by linarith) (by linarith)
  apply implicit_square o hw hz (o.short_H e h hw) hs h.square hj
    (j.proxy o.root.bound) (l:=3*d) <;> linarith

end Neighbours
end

/-
Supplement to the D24 charts for a restricted triple.
When the centre has order one at two, all four roots have contact two.
-/
noncomputable section
namespace Neighbours
open Real Finset OrderTriple OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape
variable {p : Nat.Primes} {w y : PadicAlgCl p.val} {t u : Sheet → PadicAlgCl p.val}

lemma Family.weak_two (f : Family y t u) (hw : hex.Root w) (hp : p.val = 2)
    (e : Entry137 y 0 2) : Earn (Bid p) w u (-0.07048) := by
  apply earn_equal (a:=2*(-0.0029366)) _ (by norm_num)
  intro j
  have h := f.pt j
  have o := orders137 e h.toRoot
  obtain ⟨hd,ha,hb⟩ := o.short_lowTwo e h.toRoot hp (by norm_num)
  rw [hd,ha,hb] at o
  have ho : Order (t j) 0 2 2 := by norm_num at o ⊢; exact o
  exact h.two hw hp ho.root (amTwoEven ho e h.toRoot hp le_rfl) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (bid2_zero hp)

lemma Family.weak_threeX (f : Family y t u) (hw : hex.Root w) (hp : p.val = 3)
    (e : Entry137 y 1 0) : Earn (Bid p) w u (-10.255) := by
  have hr : ∀ s, Bid p s (1/2) (-4/3) ((5+19*(-4/3))/55) := bid3 hp (by norm_num)
  have hs : ∀ s, Bid p s (1/2) (-14/9) ((5+19*(-14/9))/55) := bid3 hp (by norm_num)
  apply earn_single (r:=1) (s:=5/3) (a:=2*((5+19*(-4/3))/55)) (b:=2*((5+19*(-14/9))/55))
    (D:=fun j => padVal (t j)) (by norm_num) (by rw [f.sum_root hp]; norm_num) _ (by norm_num)
  intro j
  have h := f.pt j
  have o := orders137 e h.toRoot
  obtain ⟨h₁,h₂,h₃⟩ := o.short_three_core e h.toRoot hp
  have hd : padVal (t j) = 1 ∨ padVal (t j) = 5/3 := by
    rcases lt_trichotomy (padVal (t j)) (3/2) with he|he|he
    · exact .inl (h₁ he).symm
    · linarith [h₃ he]
    exact .inr (by linarith [h₂ he])
  have ha := o.aUnit (by rcases hd with l|l <;> linarith)
  have hb := o.under (threeAt hp) (by rcases hd with l|l <;> linarith)
  rw [ha,hb] at o
  rcases hd with hd|hd
  · rw [hd] at o
    have ht : JExact (t j) 1 (1-1) := by
      have ht := axThree o e h.toRoot hp le_rfl (by norm_num)
      norm_num at ht ⊢
      exact ht
    exact .inl ⟨hd,h.shears hw hp ht (by norm_num) o.one (by norm_num) (by norm_num) hr⟩
  rw [hd] at o
  have ht : JExact (t j) (5/3) (5/3-4/3) := by
    have ht := axThree o e h.toRoot hp (by norm_num) le_rfl
    norm_num at ht ⊢
    exact ht
  exact .inr ⟨hd,h.shears hw hp ht (by norm_num) o.one (by norm_num) (by norm_num) hs⟩

end Neighbours
end

/-
At two the factor of two in the differential of a square pays for
one full order of differentiation. This applies also to the constant 64.
-/
noncomputable section
namespace Neighbours
open Real Finset OrderTriple OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape
variable {p : ℕ} [Fact p.Prime] {x y t : PadicAlgCl p}

lemma doubleJet {a : ℝ} (hp : p = 2) (h : JExact x a (a-1)) :
    JExact (x^2) (2*a) (2*a) := by
  have hx := h.val.pow 2
  rw [Nat.cast_ofNat] at hx
  refine ⟨hx,fun j => ?_⟩
  have he := (j.proxy h.val.bound).pow 2
  rw [Nat.cast_ofNat] at he
  apply (he.der_iff le_rfl).mpr
  have hv := (((twoAt hp).coe.mul h.val.coe).bound.mul (h.der j)).mono
    (show 2*a ≤ 1+a+(a-1) by linarith)
  simpa [PadicComplex.coe_eq,map_ofNat] using hv

lemma double64 (hp : p = 2) (e : Entry137 y 0 2)
    (hs : ∃ r, y=r^2 ∧ JBound r 0 0) : JExact (64*y) 8 8 := by
  obtain ⟨r,rfl,hb⟩ := hs
  have hv : VExact p r 1 := by simpa using e.cube.val.of_pow (by decide)
  have hr := doubleJet hp ((hb.exact hv).mono (show (1:ℝ)-1 ≤ 0 by norm_num))
  have hh := doubleJet hp (show JExact (8:PadicAlgCl p) 3 (3-1) by
    have ht : JExact (2:PadicAlgCl p) 1 (1-1) :=
      ((show JBound (2:PadicAlgCl p) 0 0 by simpa using JBound.natCast (p:=p) 2).exact
        (twoAt hp)).mono (by norm_num)
    convert ht.pow_loss 3 using 1 <;> norm_num)
  have h := hh.mul hr
  norm_num at h
  exact h

lemma squareEven (o : Order t 0 2 2) (e : Entry137 y 0 2) (h : Root y t)
    (hp : p = 2) (hs : ∃ r, y=r^2 ∧ JBound r 0 0) :
    JExact (t-1) 2 1 := by
  have hw := twoAt hp
  have hz : VExact p (3:PadicAlgCl p) 0 := by simpa [hp] using SquareProfile.threes (p:=p)
  have hu := (double64 hp e hs).neg
  have he : (t-1)*(t-9)^3 = -(64*y)*t^3 := by rw [h.mul,neg_mul]
  refine ⟨o.one,fun j => ?_⟩
  apply implicit_cube o hz (o.short_H e h hw) hu he (j.proxy o.one.bound)
    (AtoB j o.one.bound hw (by norm_num) le_rfl (by norm_num))
    (fromA j o.one.bound (by norm_num)) (l:=8) <;> norm_num

variable {p : Nat.Primes} {w y : PadicAlgCl p.val} {t u : Sheet → PadicAlgCl p.val}

lemma Family.square_two (f : Family y t u) (hw : hex.Root w) (hp : p.val = 2)
    (e : Entry137 y 0 2) (hs : ∃ r, y=r^2 ∧ JBound r 0 0) : Earn (Bid p) w u 6.6914 := by
  apply earn_equal (a:=2*0.2788119) _ (by norm_num)
  intro j
  have h := f.pt j
  have o := orders137 e h.toRoot
  obtain ⟨hd,ha,hb⟩ := o.short_lowTwo e h.toRoot hp (by norm_num)
  rw [hd,ha,hb] at o
  have ho : Order (t j) 0 2 2 := by norm_num at o ⊢; exact o
  exact h.two hw hp ho.root (squareEven ho e h.toRoot hp hs) (by norm_num) le_rfl
    (by norm_num) (by norm_num) (by norm_num) (bid2_unit hp)

end Neighbours
end

/-
The missing prices at order two.
-/
noncomputable section
namespace Neighbours
open OrderTriple OrderTriple.Column Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Spectral Jets

lemma shortLong3 : 11/9*0.102 ≤ income (fee false) (1/4) (3/2) (1/2) := by
  rw [income,cut_eval (z:=10/7),cut_eval (z:=2),cut_eval (z:=18/5),cut_eval (z:=5)] <;>
    norm_num [log_midPN,log_endPN]
  linarith only [fee_long,lxPN7.1,lxPN7.2,log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,
    log_three_lt_d9,log_five_gt_d9,log_five_lt_d9]

lemma shortShort4 : 11/9*0.4405 ≤ income (fee true) (2/3) 2 1 := by
  rw [income,cut_eval (z:=10/7),cut_eval (z:=3/2),cut_eval (z:=18/5),cut_eval (z:=18/5)] <;>
    norm_num [log_midPN,log_endPN]
  rw [log_div (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
  linarith only [fee_short,lxPN7.1,lxPN7.2,log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,
    log_three_lt_d9,log_five_gt_d9,log_five_lt_d9]

lemma shortLong4 : 11/9*0.196 ≤ income (fee false) (1/2) 2 1 := by
  rw [income,cut_eval (z:=10/7),cut_eval (z:=2),cut_eval (z:=18/5),cut_eval (z:=4)] <;>
    norm_num [log_midPN,log_endPN]
  rw [show log 4 = 2*log 2 by rw [show (4:ℝ)=2^2 by norm_num, log_pow];norm_num]
  linarith only [fee_long,lxPN7.1,lxPN7.2,log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,
    log_three_lt_d9,log_five_gt_d9,log_five_lt_d9]

lemma shortLease2 {p : Nat.Primes} : Lease (Bid p) 2 0.6365 := by
  rw [Lease,show (2:ℝ)-1=1 by norm_num]
  exact ⟨_,_,Bid.of_income (by norm_num) shortShort4,Bid.of_income (by norm_num) shortLong4,
    by norm_num⟩

lemma shortPassive {p : Nat.Primes} (s : ℝ) : Bid p s 0 (-1/3) (-19/165) := by
  apply Bid.of_income (w:=0) le_rfl
  rw [income,cut_eval (z:=10/7),cut_eval (z:=10/7),cut_eval (z:=18/5),cut_eval (z:=5)] <;> norm_num

end Neighbours
end

/-
Active and passive charts above a simple factor of the centre.
-/
noncomputable section
namespace Neighbours
open Real Finset OrderTriple OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape
variable {p : Nat.Primes} {w y t u : PadicAlgCl p.val}

lemma Point.shortA (h : Point y t u) (hp : p.val ≠ 2) (o : Order t 0 2 0) (e : Entry137 y 0 2) :
    JBound (u^3-1) 2 (2-1) ∨ JBound ((-u)^3-1) 2 (2-1) := by
  have hs := amTwoA o e h.toRoot hp
  simpa using h.active o.root (twoOdd hp) hs (by norm_num) le_rfl (by norm_num)

lemma shortForward (hw : hex.Root w) (hp : p.val = 3) (h : JBound (u^3-1) 2 (2-1)) :
    Pair (Bid p) w u 0.52 := by
  have ht := chart_active hw (b:=true) h (c:=1/2) (by norm_num [vd,wild,n,hp])
    (by norm_num [depth,vf,vd,wild,n,hp])
  have hf := chart_active hw (turn h) (c:=3/2) (by norm_num [vd,wild,n,hp])
    (by norm_num [depth,vf,vd,wild,n,hp])
  rw [show (1:ℝ)/2-1= -1/2 by norm_num,
    show hex.vf p.val true=1/2 by norm_num [vf,vd,wild,n,hp]] at ht
  rw [show (3:ℝ)/2-1=1/2 by norm_num,
    show hex.vf p.val false=0 by norm_num [vf,vd,wild,n,hp]] at hf
  exact ⟨0.418,0.102,ht.net (by norm_num) (by norm_num) (bid3 hp le_rfl _) (by norm_num),
    hf.net (by norm_num) (by norm_num) (Bid.of_income (by norm_num) shortLong3) (by norm_num),
    by norm_num⟩

lemma Family.weak_threeY {t u : Sheet → PadicAlgCl p.val} (f : Family y t u)
    (hw : hex.Root w) (hp : p.val = 3) (e : Entry137 y 0 2) : Earn (Bid p) w u (-6.14) := by
  have hr : ∀ q, Bid p q (1/2) (-3/2) ((5+19*(-3/2))/55) := bid3 hp (by norm_num)
  apply earn_single (r:=0) (s:=2) (a:=0.52) (b:=2*((5+19*(-3/2))/55)) (D:=fun j => padVal (t j))
    (by norm_num) (by rw [f.sum_root hp]; norm_num) _ (by norm_num)
  intro j
  have h := f.pt j
  have o := orders137 e h.toRoot
  rcases o.short_threeY e h.toRoot hp rfl with ⟨hd,ha,hb⟩|⟨hd,ha,hb⟩
  · rw [hd,ha,hb] at o
    refine .inl ⟨hd,?_⟩
    rcases h.shortA (by omega) o e with h|h
    · exact shortForward hw hp h
    exact (shortForward hw hp h).flip
  rw [hd,ha,hb] at o
  have hv : Order (t j) (2*1) 0 (2*1+2/3) := by simpa
  have hh := amTwoB hv e h.toRoot rfl (by omega) (threeAt hp) (by norm_num)
  have ht : JExact (t j) 2 (2-4/3) := by norm_num at hh ⊢; exact hh
  exact .inr ⟨hd,h.shears hw hp ht (by norm_num) o.one (by norm_num) (by norm_num) hr⟩

end Neighbours
end

/-
Allow one additional bad prime in the central integer.
-/
noncomputable section
namespace Neighbours
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Cyclic.Shape
open Finset
variable {p : ℕ} [Fact p.Prime] {w u : PadicAlgCl p}

variable {s : Shape} {t : ℝ}
private theorem row_depth137 (hw : s.Root w) (hz : VExact p u t) :
    ∃ b : ℝ, min 0 t ≤ b ∧ b - min 0 t ≤ s.vd p ∧
      VBound p (s.row w u 0) b ∧ VBound p (s.row w u 1) b ∧
      (VExact p (s.row w u 0) b ∨ VExact p (s.row w u 1) b) := by
  rw [row_zero, row_one]
  have hw' := hw.jet.val.bound
  have hv := hw.jet_vel.val
  have h₀ := VExact.one.bound.sub_min hz.bound
  have h₁ := hw'.add_min (hv.mul hz.bound)
  rw [zero_add] at h₁
  have hn : w + s.vel w * u ≠ 0 ∨ 1-u ≠ 0 := by
    by_contra! h
    have he := hw.val_det.ne
    apply he
    unfold det
    linear_combination h.1 + s.vel w*h.2
  obtain ⟨b, hb, hb₀, hb₁, he⟩ : ∃ b, min 0 t ≤ b ∧
      VBound p (1-u) b ∧ VBound p (w + s.vel w * u) b ∧
      (VExact p (1-u) b ∨ VExact p (w + s.vel w * u) b) := by
    rcases le_total ‖w + s.vel w * u‖ ‖1-u‖ with h | h
    · have hx : 1-u ≠ 0 := hn.elim
        (fun e => norm_pos_iff.mp ((norm_pos_iff.mpr e).trans_le h)) id
      obtain ⟨b, hb⟩ := VExact.exists (p:=p) hx
      exact ⟨b, hb.bound_iff.mp h₀, hb.bound, hb.bound.of_norm_le h, Or.inl hb⟩
    · have hy : w + s.vel w * u ≠ 0 := hn.elim id
        (fun e => norm_pos_iff.mp ((norm_pos_iff.mpr e).trans_le h))
      obtain ⟨b, hb⟩ := VExact.exists (p:=p) hy
      exact ⟨b, hb.bound_iff.mp h₁, hb.bound.of_norm_le h, hb.bound, Or.inr hb⟩
  refine ⟨b, hb, ?_, hb₀, hb₁, he⟩
  rw [sub_le_iff_le_add, add_min, add_zero, le_min_iff]
  constructor
  · rw [← hw.val_det.bound_iff]
    have h := hv.mul hb₀
    rw [zero_add] at h
    exact (hb₁.add h).congr (by unfold det; ring)
  · rw [← (hw.val_det.mul hz).bound_iff]
    have h := hw'.mul hb₀
    rw [zero_add] at h
    exact (hb₁.sub h).congr (by unfold det; ring)

lemma passiveWeak (hw : hex.Root w) (hp : p ≠ 3) (hu : JExact (u^3) 0 (-1/3)) :
    ∃ s : ℝ, Chart w u s 0 (-1/3) 0 := by
  have h : JExact u 0 (-1/3) := by
    have hu' : JExact (u^3) 0 (0-1/3) := by simpa [neg_div] using hu
    have ht := hu'.of_pow (show VExact p ((3:ℕ) : PadicAlgCl p) 0 by
      simpa [hp] using SquareProfile.threes (p:=p))
    simpa [neg_div] using ht
  obtain ⟨v,h₀,h₁,hx,hy,he⟩ := row_depth137 hw h.val
  have hv : v = 0 := by simp [vd,wild,n,hp] at h₀ h₁; linarith
  subst v
  rcases he with h'|h'
  · let F := bare !![1, 0; 0, 1] (by simp [Matrix.det_fin_two])
    exact ⟨_,at_unit (F:=F) hw hp h (by norm_num) le_rfl
      (by simpa [F,bare,Flag.pivot,Flag.β] using h')
      (by simpa [F,bare,Flag.cross,Flag.α] using hy)⟩
  let F := bare !![0, 1; -1, 0] (by simp [Matrix.det_fin_two])
  exact ⟨_,at_unit (F:=F) hw hp h (by norm_num) le_rfl
    (by simpa [F,bare,Flag.pivot,Flag.β] using h')
    (by simpa [F,bare,Flag.cross,Flag.α] using hx.neg)⟩

variable {t u : Sheet → PadicAlgCl p} {y : PadicAlgCl p} {x m z : ℝ}
lemma Family.shortSum (f : Family y t u) (e : Entry137 y x m) (h₂ : VExact p (2:PadicAlgCl p) z) :
    ∑ j, padVal (t j-1) = 6*z+m := by
  have hv := value_prod univ fun j => ((f.pt j).neqs e.cube.val.ne).1
  rw [f.one] at hv
  exact hv.unique ((v64 h₂).mul e.cube.val)

variable {p : Nat.Primes} {w t y u : PadicAlgCl p.val}

lemma Point.weakRegular (h : Point y t u) (hw : hex.Root w) (hp : 5 ≤ p.val)
    (ht : JExact t 0 (-1/3)) : Net (Bid p) w u (-19/165) := by
  have hv := h.jcubed (d:=0) (r:=1/3) (by simpa [neg_div] using ht) (twoOdd (by omega))
  have hz : JExact (u^3) 0 (-1/3) := by simpa [neg_div] using hv
  obtain ⟨s,hs⟩ := passiveWeak hw (by omega) hz
  exact hs.net le_rfl (by norm_num) (shortPassive s) (by norm_num)

lemma Family.weak_five {t u : Sheet → PadicAlgCl p.val} (f : Family y t u)
    (hw : hex.Root w) (hp : 5 ≤ p.val) (e : Entry137 y 0 2) : Earn (Bid p) w u (-0.17) := by
  have h₂ := twoOdd (by omega : p.val ≠ 2)
  have h₃ : VExact p.val (3:PadicAlgCl p.val) 0 := by
    simpa [show p.val ≠ 3 by omega] using SquareProfile.threes (p:=p.val)
  apply earn_single (r:=2) (s:=0) (a:=0.6365) (b:=2*(-19/165)) (D:=fun j => padVal (t j-1))
    (by norm_num) (by simpa using f.shortSum e h₂) _ (by norm_num)
  intro j
  have h := f.pt j
  have o := orders137 e h.toRoot
  obtain ⟨hd,⟨ha,hb⟩|⟨ha,hb⟩⟩ := o.short_large e h.toRoot hp
  · rw [hd,ha,hb] at o
    exact .inl ⟨ha,shortLease2.use hw (by omega) (by norm_num) (h.shortA (by omega) o e)⟩
  rw [hd,ha,hb] at o
  have ho : Order (t j) (2*0) 0 (2*0+2/3) := by simpa
  have hv := amTwoB ho e h.toRoot rfl (by omega) h₃ le_rfl
  have ht : JExact (t j) 0 (-1/3) := by simpa [neg_div] using hv
  exact .inr ⟨ha,(h.weakRegular hw hp ht).pair (h.minus.weakRegular hw hp ht) (by norm_num)⟩

end Neighbours
end

/-
A height estimate adapted to three consecutive weakly powerful numbers.
Local prices for the centre and the two exceptional small primes.
-/
noncomputable section
namespace Neighbours
open Real Finset OrderTriple OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape

variable {p : Nat.Primes} {w y : PadicAlgCl p.val} {t u : Sheet → PadicAlgCl p.val}
    {a x : ℕ} {g g' : ℝ}

lemma Earn.weaken (h : Earn (Bid p) w u g) (hh : g' ≤ g) : Earn (Bid p) w u g' := by
  obtain ⟨f,hf,hg⟩ := h
  exact ⟨f,hf,hh.trans hg⟩

def rebateTwo (a : ℕ) : ℝ := if a = 0 then -0.071 else 2.93
def rebateThree (a : ℕ) : ℝ := if a = 0 then -10.255 else -8.63
def rebateFive (a : ℕ) : ℝ := if a = 1 then -2.66 else 0

lemma rebate_two (a : ℕ) (ha : a ≠ 1) :
    2.49*a + rebateTwo a ≤ ((2*a:ℕ):ℝ)+dyBonus (2*a) := by
  rcases show a=0 ∨ a=2 ∨ a=3 ∨ 4 ≤ a by omega with h|h|h|h
  · subst a; norm_num [dyBonus,rebateTwo]
  · subst a; norm_num [dyBonus,rebateTwo]
  · subst a; norm_num [dyBonus,rebateTwo]
  have hv : (4:ℝ) ≤ a := by exact_mod_cast h
  simp only [dyBonus,rebateTwo,ite_eq_right (by omega : a ≠ 0),ite_eq_right (by omega : 2*a ≠ 0),
    ite_eq_right (by omega : 2*a ≠ 3),ite_eq_right (by omega : 2*a ≠ 4),
    ite_eq_right (by omega : 2*a ≠ 5),ite_eq_right (by omega : 2*a ≠ 6)]
  push_cast
  linarith

lemma rebate_three (a : ℕ) (ha : a ≠ 1) :
    2.49*a + rebateThree a ≤ ((2*a:ℕ):ℝ)+triBonus (2*a) := by
  rcases show a=0 ∨ a=2 ∨ 3 ≤ a by omega with h|h|h
  · subst a; norm_num [triBonus,rebateThree]
  · subst a; norm_num [triBonus,rebateThree]
  have hv : (3:ℝ) ≤ a := by exact_mod_cast h
  simp only [triBonus,rebateThree,ite_eq_right (by omega : a ≠ 0),ite_eq_right (by omega : 2*a ≠ 0),
    ite_eq_right (by omega : 2*a ≠ 3),ite_eq_right (by omega : 2*a ≠ 4)]
  push_cast
  linarith

lemma earn_large137 (f : Family y t u) (hw : hex.Root w) (hp : 5 ≤ p.val)
    (ha : a ≠ 1) (e : Entry y x (2*a:ℕ)) : Earn (Bid p) w u (2.49*a) := by
  rcases show a=0 ∨ a=2 ∨ 3 ≤ a by omega with h|h|h
  · subst a
    norm_num at e ⊢
    exact f.good hw hp e bid_flat
  · subst a
    norm_num at e ⊢
    exact f.large hw hp e (by norm_num) bid_flat (lease_four le_rfl) (by norm_num)
  have hv : (3:ℝ) ≤ a := by exact_mod_cast h
  push_cast at e
  exact f.large hw hp e (by linarith) bid_flat (lease_five (by linarith) le_rfl) (by linarith)

def price137 (p : ℕ) (a : ℕ) : ℝ :=
  2.49*a + if p=2 then rebateTwo a else if p=3 then rebateThree a else rebateFive a

lemma earn137 (f : Family y t u) (hw : hex.Root w) (e : Entry137 y x (2*a:ℕ))
    (hs : ∃ r, y=r^2 ∧ JBound r 0 0) (hv : x=0 ∨ a=0)
    (h₂ : p.val=2 → x≠0 ∨ a≠0) (hx : x=1 → p.val=3) :
    Earn (Bid p) w u (price137 p.val a) := by
  by_cases h : a = 1
  · subst a
    have hz := hv.resolve_right (by decide)
    subst x
    norm_num at e
    rcases prime_cases p.val with hp|hp|hp
    · exact (f.square_two hw hp e hs).weaken (by norm_num [price137,hp,rebateTwo])
    · exact (f.weak_threeY hw hp e).weaken (by norm_num [price137,hp,rebateThree])
    exact (f.weak_five hw hp e).weaken (by
      norm_num [price137,show p.val≠2 by omega,show p.val≠3 by omega,rebateFive])
  by_cases hl : x=1
  · have hp := hx hl
    subst x
    have hz := hv.resolve_left (by decide)
    subst a
    norm_num at e
    exact (f.weak_threeX hw hp e).weaken (by norm_num [price137,hp,rebateThree])
  have hm : 2*a=0 ∨ 3 ≤ 2*a := by omega
  have er : Entry y x (2*a:ℕ) := by
    refine ⟨e.square,e.cube,?_,?_,?_,?_⟩
    · norm_cast; omega
    · norm_cast; omega
    · norm_cast; omega
    intro hp
    have := h₂ hp
    norm_cast
    omega
  unfold price137
  rcases prime_cases p.val with hp|hp|hp
  · rw [ite_eq_left hp]
    exact (earn_two hp hw f hm er).weaken (rebate_two a h)
  · rw [ite_eq_right (by omega : p.val ≠ 2),ite_eq_left hp]
    exact (earn_three hp hw f hm er).weaken (rebate_three a h)
  rw [ite_eq_right (by omega : p.val ≠ 2),ite_eq_right (by omega : p.val ≠ 3),
    rebateFive,ite_eq_right h,add_zero]
  exact earn_large137 f hw hp h er

end Neighbours
end

/-
A restricted triple, with an optional extra simple 5 at its centre.
The prime 2 cannot divide the product of the outer two terms just once.
-/
noncomputable section
namespace Neighbours
open OrderTriple Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

def Weak137 (m : ℕ) : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ m → p^2 ∣ m

structure Triple137 (n : ℕ) : Prop where
  left : Weak137 (n-1)
  right : Weak137 (n+1)
  mid : ∀ p : ℕ, p.Prime → 5 < p → p ∣ n → p^2 ∣ n

variable {p n m : ℕ}

lemma squareMod137 (n : ℕ) : n^2 % 4 = 0 ∨ n^2 % 4 = 1 := by
  rw [Nat.pow_mod]
  have : n % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases n % 4 <;> decide

lemma entry137 [Fact p.Prime] (hm : 0 < m) (he : m+1=n^2) :
    Entry137 ((n^2:ℕ):PadicAlgCl p) (m.factorization p) (2*n.factorization p:ℕ) := by
  refine ⟨?_,?_,by positivity⟩
  · rw [← he,Nat.cast_add,Nat.cast_one,show 1-((m:PadicAlgCl p)+1) = -m by ring]
    exact (nat_jet hm).neg
  rw [← val_pow]
  exact nat_jet (by omega)

lemma Triple137.leftOrder (h : Triple137 n) (hm : 0 < m) (he : m+1=n^2) (hp : p.Prime)
    (hv : m.factorization p=1) : p=3 := by
  have : Fact p.Prime := ⟨hp⟩
  have hd : p ∣ m := (hp.dvd_iff_one_le_factorization hm.ne').mpr (by omega)
  have hb : ¬p^2 ∣ m := fun h' => by
    have := (hp.pow_dvd_iff_le_factorization hm.ne').mp h'
    omega
  rcases prime_cases p with h₂|h₃|h₅
  · subst p
    have := squareMod137 n
    rw [← he] at this
    change ¬4 ∣ m at hb
    omega
  · exact h₃
  have hn : 0 < n := Nat.pos_of_ne_zero (fun hz => by subst n; simp at he)
  have hv' : m=(n-1)*(n+1) := by
    have h' := Nat.sub_add_cancel (show 1 ≤ n from hn)
    have hl : (n-1)*(n+1)+1=n^2 := by
      have hl (x : ℕ) : x*((x+1)+1)+1=(x+1)^2 := by ring
      simpa only [h'] using hl (n-1)
    omega
  rw [hv'] at hd hb
  exfalso
  rcases hp.dvd_mul.mp hd with hh|hh
  · exact hb (dvd_mul_of_dvd_left (h.left _ hp h₅ hh) _)
  exact hb (dvd_mul_of_dvd_right (h.right _ hp h₅ hh) _)

lemma orders137_nat (hm : 0 < m) (he : m+1=n^2) (hp : p.Prime) :
    (m.factorization p=0 ∨ n.factorization p=0) ∧
    (p=2 → m.factorization p ≠ 0 ∨ n.factorization p ≠ 0) := by
  have : Fact p.Prime := ⟨hp⟩
  have hv := val_pow (m:=n) (k:=2) p
  rw [← he] at hv
  have hc : m.Coprime (m+1) := Nat.coprime_self_add_right.mpr m.coprime_one_right
  constructor
  · by_cases hd : p ∣ m
    · have := vanishes (cop_not hc hd)
      omega
    exact .inl (vanishes hd)
  intro h
  subst p
  by_cases hd : 2 ∣ m
  · exact .inl (Nat.prime_two.factorization_pos_of_dvd hm.ne' hd).ne'
  have hg := Nat.prime_two.factorization_pos_of_dvd (by omega : m+1 ≠ 0) (by omega)
  omega

def gross137 (n : ℕ) (p : Nat.Primes) := price137 p.val (n.factorization p.val)

lemma Triple137.total (h : Triple137 n) (hn : 0 < n) : HasPrimeSum (gross137 n)
    (2.49*log n+rebateTwo (n.factorization 2)*log 2+rebateThree (n.factorization 3)*log 3+
    rebateFive (n.factorization 5)*log 5) := by
  have h5 := HasPrimeSum.single (by decide : Nat.Prime 5) (rebateFive (n.factorization 5))
  rw [Nat.cast_ofNat] at h5
  refine (((((HasPrimeSum.factorization n).const_mul _).add (HasPrimeSum.two.const_mul _)).add
    (HasPrimeSum.three.const_mul _)).add h5).congr ?_
  intro p
  rcases prime_cases p.val with hp|hp|hp
  · norm_num [gross137,price137,hp]
  · norm_num [gross137,price137,hp]
  rcases hp.eq_or_lt with r|r
  · norm_num [gross137,price137,← r]
  have hl : n.factorization p.val ≠ 1 := by
    intro hv
    have hd := (p.property.dvd_iff_one_le_factorization hn.ne').mpr hv.ge
    have := (p.property.pow_dvd_iff_le_factorization hn.ne').mp (h.mid p.val p.property r hd)
    omega
  simp [gross137,price137,rebateFive,hl,show p.val≠2 by omega,show p.val≠3 by omega,
    show p.val≠5 by omega]

end Neighbours
end

/-
Global comparison for the degree-24 cover of the square of the centre.
-/
noncomputable section
namespace Neighbours
open OrderTriple NumberField Filter Finset Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open scoped Classical BigOperators

local instance : Algebra.IsAlgebraic ℚ Qbar := Bridge.qbar_alg
local instance : IsAlgClosure ℚ Qbar := Bridge.qbar_algClosure

lemma Point.shortIntegral {p : Nat.Primes} {t u y : PadicAlgCl p.val} {x m : ℝ}
    (h : Point y t u) (e : Entry137 y x m) : 0 ≤ padVal (u^3) := by
  have ht := (orders137 e h.toRoot).short_d0 e h.toRoot
  have hu := (SquareProfile.val (pow_ne_zero 3 h.nonzero)).pow 2
  rw [← pow_mul,show 3*2=6 by decide,h.power] at hu
  have hh := hu.unique (SquareProfile.val h.nz)
  norm_num at hh
  linarith

variable {n : ℕ}

theorem Triple137.height (h : Triple137 n) (hn : 2^33 ≤ n) :
    0.49*log n+rebateTwo (n.factorization 2)*log 2+rebateThree (n.factorization 3)*log 3+
      rebateFive (n.factorization 5)*log 5 ≤ 6*log 2+12.4/100+24*(log 3/4-0.3028927) := by
  have hv : 2^66 ≤ n^2 := by
    rw [show 66=33*2 by decide,pow_mul]
    exact Nat.pow_le_pow_left hn 2
  have hl : 2000*(100:ℝ)^9 < 64*((n^2:ℕ):ℝ) := by
    have h' : (2:ℝ)^66 ≤ ((n^2:ℕ):ℝ) := by exact_mod_cast hv
    linarith only [h']
  have hg := h.total (by omega)
  suffices hh : primeSum (gross137 n) ≤ log ((n^2:ℕ):ℝ) + 6*log 2 + 12.4/100 +
      24*(log 3/4 - 0.3028927) by
    rw [hg.eq,Nat.cast_pow,log_pow,Nat.cast_ofNat] at hh
    linarith only [hh]
  obtain ⟨w,hw⟩ := Shape.hex.exists_root Qbar
  obtain ⟨t,u,f⟩ := family ((n^2:ℕ):Qbar)
  have hs : Safe ((n^2:ℕ):Qbar) := safe_big (by omega)
  refine comparison (z:=signed u) hw (fun i => (f.signed i).identified hs hw)
    (fun i => (f.signed i).nonzero) (fun i => (f.signed i).denom hs.nz) hg.fin ?_ ?_
  · intro σ
    have hf := f.map σ
    rw [map_natCast] at hf
    simp_rw [signed_map]
    simpa only [Complex.norm_natCast] using hf.arch (C:=100) (by norm_num)
      (by simpa only [Complex.norm_natCast] using hl)
  intro p σ
  have hf := f.map σ
  rw [map_natCast] at hf
  have hm : 0 < n^2-1 := by omega
  have he : n^2-1+1=n^2 := by omega
  have e := entry137 (p:=p.val) hm he
  obtain ⟨h₀,h₂⟩ := orders137_nat hm he p.property
  have hr := earn137 (p:=p) hf (root_map σ hw) e
    ⟨n,Nat.cast_pow _ _,JBound.natCast n⟩ h₀ h₂ (h.leftOrder hm he p.property)
  obtain ⟨d,hd,hd'⟩ := hr
  simp_rw [signed_map]
  exact ⟨d,hd,hd',fun j => (hf.signed j).shortIntegral (p:=p) e⟩

def cutoff137 (a b c : ℕ) : ℕ :=
  (if a=0 then 6 else 0)+(if b=0 then 5 else 0)+(if c=1 then 46 else 33)

lemma cutoff137_lb (a b c : ℕ) : 33 ≤ cutoff137 a b c := by
  unfold cutoff137
  split_ifs <;> omega

lemma cutoff137_price (a b c : ℕ) :
    6*log 2+12.4/100+24*(log 3/4-0.3028927) <
    0.49*(cutoff137 a b c*log 2)+rebateTwo a*log 2+rebateThree b*log 3+
      rebateFive c*log 5 := by
  unfold cutoff137 rebateTwo rebateThree rebateFive
  split_ifs <;> push_cast <;>
    linarith only [log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9,
      log_five_gt_d9,log_five_lt_d9]

theorem Triple137.cap (h : Triple137 n) :
    n < 2^cutoff137 (n.factorization 2) (n.factorization 3) (n.factorization 5) := by
  by_contra! h'
  have hl := (Nat.pow_le_pow_right (by decide : 0 < 2) (cutoff137_lb _ _ _)).trans h'
  have hp := cutoff137_price (n.factorization 2) (n.factorization 3) (n.factorization 5)
  have hlog := log_le_log (by positivity : (0:ℝ) < 2^cutoff137
    (n.factorization 2) (n.factorization 3) (n.factorization 5))
    (show (2:ℝ)^cutoff137 (n.factorization 2) (n.factorization 3) (n.factorization 5) ≤ n by
      exact_mod_cast h')
  rw [log_pow] at hlog
  linarith only [h.height hl,hp,hlog]

end Neighbours
end
