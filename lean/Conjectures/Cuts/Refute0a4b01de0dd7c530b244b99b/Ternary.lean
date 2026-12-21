import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Ordinary
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Columns

/-
SPDX-License-Identifier: Apache-2.0
The simple and secondary sheets at three.
The spectral and local arguments adapt Oai14OrderTriple by OpenAI and Goldbach.FctBalanced.
-/

/-
Summing the unweighted and active charts at three.
-/
noncomputable section
namespace Neighbours
open Real Finset OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape
variable {p : ℕ} [Fact p.Prime] {w y t u : PadicAlgCl p} {R : Rate}
  {x m g a b d r s : ℝ}

lemma Point.den_unit (h : Point y t u) (ht : VExact p t d) (hd : 0 ≤ d)
    (hv : VExact p (t-1) 0) : VExact p (1-u) 0 := by
  have hu := h.vcubed ht
  have hh : VBound p (u^3) 0 := hu.bound.mono (by linarith)
  have hl := (hu.of_pow (by decide : 3 ≠ 0))
  have hc : VBound p u 0 := hl.bound.mono (by push_cast; linarith)
  have he : t-1 = (u-1)*((u^2+u+1)*(u^3+1)) := by rw [← h.power]; ring
  rw [he] at hv
  obtain ⟨q,hq⟩ := VExact.exists (p:=p) (left_ne_zero_of_mul hv.ne)
  have hn := hq.bound_iff.mp (hc.sub VExact.one.bound)
  have hz : VBound p ((u^2+u+1)*(u^3+1)) 0 := by
    have hx := ((hc.pow 2).mono (show (0:ℝ) ≤ _ by simp)).add hc
    exact ((hx.add VExact.one.bound).mul (hh.add VExact.one.bound)).mono (by simp)
  have hp := hv.bound_iff.mp (hq.bound.mul hz)
  rw [show 1-u=-(u-1) by ring]
  exact SquareProfile.align hq.neg rfl (by linarith)

lemma Point.shear (h : Point y t u) (hw : hex.Root w) (hp : p = 3)
    (ht : JExact t d (d-r)) (hd : 0 ≤ d) (hv : VExact p (t-1) 0)
    (hs : s ≤ -1/2) (hs' : s-1/2 ≤ d/6-r-1)
    (hr : ∀ q, R q (1/2) s a) : Net R w u a := by
  have h6 : VExact p ((6:ℕ):PadicAlgCl p) 1 :=
    SquareProfile.align ((twoOdd (by omega : p ≠ 2)).mul (threeAt hp)) (by norm_num) (by norm_num)
  have hn := h.den_unit ht.val hd hv
  rw [← h.power] at ht
  have hu : JExact u (d/6) (d/6-r-1) := by simpa using ht.of_pow h6
  obtain ⟨q,hq⟩ := chart_shear hw hp (hu.mono hs') (by linarith) hs hn
  exact hq.net (by norm_num) (by linarith) (hr q) (by linarith)

lemma Point.shears (h : Point y t u) (hw : hex.Root w) (hp : p = 3)
    (ht : JExact t d (d-r)) (hd : 0 ≤ d) (hv : VExact p (t-1) 0)
    (hs : s ≤ -1/2) (hs' : s-1/2 ≤ d/6-r-1)
    (hr : ∀ q, R q (1/2) s a) : Pair R w u (2*a) :=
  Pair.net_of_both (h.shear hw hp ht hd hv hs hs' hr)
    (h.minus.shear hw hp ht hd hv hs hs' hr)

lemma Point.three_B (h : Point y t u) (hw : hex.Root w) (hp : p = 3)
    (o : Order t 2 0 (2+m/3)) (e : Entry y 0 m)
    (hr : ∀ q, R q (1/2) (-7/6) a) : Pair R w u (2*a) := by
  have hv : Order t (2*1) 0 (2*1+m/3) := by simpa
  have hh := cube_odd_B hv e h.toRoot (by omega) (threeAt hp) (by norm_num)
  have ht : JExact t 2 (2-1) := by norm_num at hh ⊢; exact hh
  exact h.shears hw hp ht (by norm_num) o.one (by norm_num) (by norm_num) hr

variable {t u : Sheet → PadicAlgCl p}

lemma Family.three_X (f : Family y t u) (hw : hex.Root w) (hp : p = 3)
    (e : Entry y x 0) (hx : 2 ≤ x)
    (hr : ∀ q, R q (1/2) (-1) a) (hg : g ≤ 24*a) : Earn R w u g := by
  apply earn_equal (a:=2*a) _ (by linarith)
  intro j
  have h := f.pt j
  have o := orders e h.toRoot
  obtain ⟨hd,ha,hb⟩ := o.threeX e h.toRoot hp (by linarith)
  rw [hd,ha,hb] at o
  have ht := square_three o e h.toRoot hp hx
  have hh : JExact (t j) (3/2) (3/2-3/4) := by norm_num; exact ht
  exact h.shears hw hp hh (by norm_num) o.one (by norm_num) (by norm_num) hr

lemma Family.three_unit (f : Family y t u) (hw : hex.Root w) (hp : p = 3)
    (e : Entry y 0 0) (hr : ∀ q, R q (1/2) (-1/2) a)
    (hr' : ∀ q, R q (1/2) (-7/6) b) (hg : g ≤ 6*a+18*b) : Earn R w u g := by
  apply earn_single (r:=0) (s:=2) (a:=2*a) (b:=2*b) (D:=fun j => padVal (t j))
    (by norm_num) (by rw [f.sum_root hp]; norm_num) _ (by linarith)
  intro j
  have h := f.pt j
  have o := orders e h.toRoot
  rcases o.threeY e h.toRoot hp rfl with ⟨hd,ha,hb⟩|⟨hd,ha,hb⟩
  · rw [hd,ha,hb] at o
    have ht := square_ordinary o e h.toRoot (by omega)
    have hh : JExact (t j) 0 (0-0) := by simpa
    exact .inl ⟨hd,h.shears hw hp hh le_rfl o.one le_rfl (by norm_num) hr⟩
  rw [hd,ha,hb] at o
  exact .inr ⟨hd,h.three_B hw hp o e hr'⟩

lemma Family.three_Y (f : Family y t u) (hw : hex.Root w) (hp : p = 3)
    (e : Entry y x m) (hm : 3 ≤ m) (hl : Lease3 R m a)
    (hr : ∀ q, R q (1/2) (-7/6) b) (hg : g ≤ 3*a+18*b) : Earn R w u g := by
  have hx := e.xpos (by linarith)
  subst x
  apply earn_single (r:=0) (s:=2) (a:=a) (b:=2*b) (D:=fun j => padVal (t j))
    (by norm_num) (by rw [f.sum_root hp]; norm_num) _ (by linarith)
  intro j
  have h := f.pt j
  have o := orders e h.toRoot
  rcases o.threeY e h.toRoot hp rfl with ⟨hd,ha,hb⟩|⟨hd,ha,hb⟩
  · rw [hd,ha,hb] at o
    exact .inl ⟨hd,hl.use hw hp hm (h.ordinary_A (by omega) o e (by linarith))⟩
  rw [hd,ha,hb] at o
  exact .inr ⟨hd,h.three_B hw hp o e hr⟩

end Neighbours
end

/-
Pointwise bounds for the two nontrivial orbits at three.
-/
noncomputable section
namespace Neighbours
open Real OrderTriple OrderTriple.Column OrderTriple.Energy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Jets
open scoped Classical
variable {p : Nat.Primes} {F : Fontaine p} {s : ℂ_[p]}
    {c d x w a b δ g q : ℝ}

lemma rise3PN (hd : d ≤ -1/2) (h : d ≤ δ) :
    (1+d)/3 ≤ risePay 3 0 (1/2) δ := by
  simp only [risePay,previousPN,min_def,max_def]
  grind

lemma joint3PN (hd : d ≤ -1/2) (h : d ≤ δ) :
    1/3+d ≤ joint (1/3) 0 (1/2) δ := by
  rw [joint]
  simp only [le_min_iff]
  constructor <;> grind

end Neighbours
end

/-
The ternary payment at weight zero, uniformly in the penalty.
-/
noncomputable section
namespace Neighbours
open Real OrderTriple OrderTriple.Column OrderTriple.Energy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Jets
open scoped Classical
variable {p : Nat.Primes} {F : Fontaine p} {s : ℂ_[p]}
    {c d x w a b δ g q : ℝ}

lemma pay3PN (hp : p.val = 3) (hs : VBound p s (1/2))
    (hδ : DerivAt F s (1/2) δ) (hd : d ≤ -1/2) (he : d ≤ δ) :
    PayPN F s .D 0 (11/9*((5+19*d)/55)) := by
  refine envelope3PN (by linarith) (coverPlanPN3
    (f:=linearRead ((1+d)/3) 0 0) (r:=linearRead (1/6) 0 0)
    (u:=linearRead (1/3+d) 0 0) (v:=linearRead d 0 0)
    hp ?_ ?_ ?_ ?_ ?_)
  · refine segment_read le_rfl (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    rw [show x=0 by linarith,zero_mul,add_zero]
    exact risePN hs hδ le_rfl (by norm_num) (by rw [hp,Nat.cast_ofNat]; exact rise3PN hd he)
  · refine segment_read le_rfl (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    rw [show x=0 by linarith]
    exact twinPN hs (by norm_num) (by norm_num) (by norm_num [hp])
  · refine segment_read le_rfl (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    rw [show x=0 by linarith,zero_mul,add_zero]
    exact pair_singlePN hs hδ le_rfl (by norm_num) (by rw [hp,Nat.cast_ofNat]; exact joint3PN hd he)
  · refine segment_read le_rfl (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    rw [show x=0 by linarith,zero_mul,add_zero]
    exact single_pairPN hs hδ le_rfl (by norm_num) (le_min (by linarith) he)
  rw [amount_read,amount_read,amount_read,amount_read] <;> norm_num
  linarith

lemma bid3 (hp : p.val = 3) (hd : d ≤ -1/2) (q : ℝ) :
    Bid p q (1/2) d ((5+19*d)/55) := by
  intro t hj _ _
  refine ⟨0,le_rfl,fun F => ?_⟩
  obtain ⟨δ,he,hδ⟩ := choose_deriv F (deriv_val F hj) (1/2)
  rw [mul_zero,add_zero]
  exact pay3PN hp hj.val.coe hδ hd he

end Neighbours
end

/-
At three the three sheets of positive root order have a common payment.
-/
noncomputable section
namespace Neighbours
open Real OrderTriple OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape
variable {p : Nat.Primes} {w y : PadicAlgCl p.val}
  {t u : Sheet → PadicAlgCl p.val} {x : ℝ}

def triBonus (b : ℕ) : ℝ :=
  if b = 0 then -6.1091 else if b = 3 then -5.52672 else if b = 4 then -4.92739 else
  -4.41945+0.35546*(b-5:ℝ)

lemma earn_three (hp : p.val = 3) (hw : hex.Root w) (f : Family y t u)
    {b : ℕ} (hb : b = 0 ∨ 3 ≤ b) (e : Entry y x b) :
    Earn (Bid p) w u (b+triBonus b) := by
  have hr := bid3 hp (d:=-7/6) (by norm_num)
  rcases show b=0 ∨ b=3 ∨ b=4 ∨ 5 ≤ b by omega with h|h|h|h
  · subst b
    rw [Nat.cast_zero] at e
    rcases e.sx with hx | hx
    · subst x
      exact f.three_unit hw hp e (bid3 hp le_rfl) hr (by norm_num [triBonus])
    exact f.three_X hw hp e hx (bid3 hp (by norm_num)) (by norm_num [triBonus])
  · subst b
    rw [Nat.cast_ofNat] at e
    exact f.three_Y hw hp e le_rfl (tri_three le_rfl) hr (by norm_num [triBonus])
  · subst b
    rw [Nat.cast_ofNat] at e
    exact f.three_Y hw hp e (by norm_num) (tri_four le_rfl) hr (by norm_num [triBonus])
  have he : (5:ℝ) ≤ b := by exact_mod_cast h
  refine f.three_Y hw hp e (by linarith) (tri_five he le_rfl) hr ?_
  simp only [triBonus,ite_eq_right (by omega : b ≠ 0),ite_eq_right (by omega : b ≠ 3),
    ite_eq_right (by omega : b ≠ 4)]
  linarith

end Neighbours
end
