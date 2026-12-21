import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Ordinary
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Columns

/-
SPDX-License-Identifier: Apache-2.0
The dyadic sheets and their two signs.
The spectral and local arguments adapt Oai14OrderTriple by OpenAI and Goldbach.FctBalanced.
-/

/-
The three depth regimes at two.
-/
noncomputable section
namespace Neighbours
open Real Finset OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape
variable {p : ℕ} [Fact p.Prime] {w y t u : PadicAlgCl p} {R : Rate}
  {x m g a b h c d r s l : ℝ}

lemma Point.binary (v : Point y t u) (hw : hex.Root w) (hp : p = 2)
    (ht : VExact p t 0) (hj : JExact (t-1) a d)
    (hc : 0 < c) (hc' : c ≤ 1) (ha : 2*c ≤ a)
    (hs : 1+s ≤ c) (hd : 1+s ≤ d) (hr : R (hex.weightLog true) c s g) :
    Net R w u g := by
  have hv := v.short ht (twoAt hp) hj hc.le ha hc' hs hd
  have hu := chart_shallow hw (by omega) hv hc (by linarith)
  exact hu.net hc.le (by linarith) hr (by linarith)

lemma Point.two (v : Point y t u) (hw : hex.Root w) (hp : p = 2)
    (ht : VExact p t 0) (hj : JExact (t-1) a d)
    (hc : 0 < c) (hc' : c ≤ 1) (ha : 2*c ≤ a)
    (hs : 1+s ≤ c) (hd : 1+s ≤ d) (hr : R (hex.weightLog true) c s g) :
    Pair R w u (2*g) := Pair.net_of_both (v.binary hw hp ht hj hc hc' ha hs hd hr)
      (v.minus.binary hw hp ht hj hc hc' ha hs hd hr)

variable {t u : Sheet → PadicAlgCl p}

lemma Family.two_zero (f : Family y t u) (hw : hex.Root w) (hp : p = 2)
    (e : Entry y x 0) (hr : R (hex.weightLog true) (3/4) (-1) a)
    (hg : g ≤ 24*a) : Earn R w u g := by
  apply earn_equal (a:=2*a) _ (by linarith)
  intro j
  have v := f.pt j
  have o := orders e v.toRoot
  obtain ⟨hd,ha,hb⟩ := o.lowTwo e v.toRoot hp (by norm_num)
  rw [hd,ha,hb] at o
  have ho : Order (t j) 0 (3/2) (3/2) := by norm_num at o ⊢; exact o
  exact v.two hw hp ho.root (square_two ho e v.toRoot hp) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr

lemma Family.two_middle (f : Family y t u) (hw : hex.Root w) (hp : p = 2)
    (e : Entry y x m) (hm : 3 ≤ m) (hm' : m ≤ 6)
    (hr : R (hex.weightLog true) 1 s a) (hs : s ≤ 0) (hs' : s ≤ m/2-2)
    (hg : g ≤ 24*a) : Earn R w u g := by
  have hx := e.xpos (by linarith)
  subst x
  apply earn_equal (a:=2*a) _ (by linarith)
  intro j
  have v := f.pt j
  have o := orders e v.toRoot
  obtain ⟨hd,ha,hb⟩ := o.lowTwo e v.toRoot hp hm'
  rw [hd,ha,hb] at o
  have hv := cube_two o e v.toRoot hp (by linarith)
  rw [min_eq_left (by linarith)] at hv
  exact v.two hw hp o.root hv (by norm_num) le_rfl (by linarith) (by linarith)
    (by linarith) hr

lemma Family.two_high (f : Family y t u) (hw : hex.Root w) (hp : p = 2)
    (e : Entry y x m) (hm : 7 ≤ m)
    (hr : R (hex.weightLog true) 1 0 a) (hl : Lease R (m-4) b)
    (hg : g ≤ 3*b+18*a) : Earn R w u g := by
  have hx := e.xpos (by linarith)
  subst x
  apply earn_single (r:=m-3) (s:=3) (a:=b) (b:=2*a) (D:=fun j => padVal (t j-1))
    (by linarith) (by rw [f.sum_one e (twoAt hp)]; ring) _ (by linarith)
  intro j
  have v := f.pt j
  have o := orders e v.toRoot
  obtain ⟨hd,⟨ha,hb⟩|⟨ha,hb⟩⟩ := o.highTwo e v.toRoot hp (by linarith)
  · rw [hd,ha,hb] at o
    have ht := cube_two o e v.toRoot hp (by linarith)
    rw [min_self,show m-3+3-4 = m-3-1 by ring] at ht
    have hv := v.active o.root (twoAt hp) ht (by linarith) (by norm_num) le_rfl
    rw [show m-3-1 = m-4 by ring] at hv
    exact .inl ⟨ha,hl.use hw (by omega) (by linarith) hv⟩
  rw [hd,ha,hb] at o
  have ht := cube_two o e v.toRoot hp (by norm_num)
  rw [min_eq_right (by linarith)] at ht
  exact .inr ⟨ha,v.two hw hp o.root ht (by norm_num) le_rfl
    (by norm_num) (by norm_num) (by norm_num) hr⟩

end Neighbours
end

/-
At high dyadic order the three secondary sheets each have a pair of
directions with contact two and first derivative order at least one.
-/
noncomputable section
namespace Neighbours
open Real Finset OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape
variable {p : ℕ} [Fact p.Prime] {w y t u : PadicAlgCl p} {R : Rate}
  {x m g a b : ℝ}

lemma Point.secondary (h : Point y t u) (hw : hex.Root w) (hp : p = 2)
    (o : Order t 0 3 b) (hb : 3 ≤ b) (e : Entry y 0 m)
    (hr : Lease R 2 a) : Pair R w u a := by
  have ht := cube_two o e h.toRoot hp (by norm_num)
  rw [min_eq_right hb,show (3:ℝ)+3-4 = 3-1 by norm_num] at ht
  have hh := h.active o.root (twoAt hp) ht (by norm_num) (by norm_num) le_rfl
  rw [show (3:ℝ)-1 = 2 by norm_num] at hh
  exact hr.use hw (by omega) (by norm_num) hh

variable {t u : Sheet → PadicAlgCl p}

lemma Family.two_six (f : Family y t u) (hw : hex.Root w) (hp : p = 2)
    (e : Entry y x 6) (hr : Lease R 2 a) (hg : g ≤ 12*a) : Earn R w u g := by
  have hx := e.xpos (by norm_num)
  subst x
  apply earn_equal _ hg
  intro j
  have h := f.pt j
  have o := orders e h.toRoot
  obtain ⟨hd,ha,hb⟩ := o.lowTwo e h.toRoot hp le_rfl
  rw [hd,ha,hb,show ((6:ℝ)+6)/4 = 3 by norm_num] at o
  exact h.secondary hw hp o le_rfl e hr

lemma Family.two_full (f : Family y t u) (hw : hex.Root w) (hp : p = 2)
    (e : Entry y x m) (hm : 7 ≤ m)
    (hr : Lease R 2 a) (hl : Lease R (m-4) b)
    (hg : g ≤ 3*b+9*a) : Earn R w u g := by
  have hx := e.xpos (by linarith)
  subst x
  apply earn_single (r:=m-3) (s:=3) (a:=b) (b:=a) (D:=fun j => padVal (t j-1))
    (by linarith) (by rw [f.sum_one e (twoAt hp)]; ring) _ (by linarith)
  intro j
  have v := f.pt j
  have o := orders e v.toRoot
  obtain ⟨hd,⟨ha,hb⟩|⟨ha,hb⟩⟩ := o.highTwo e v.toRoot hp (by linarith)
  · rw [hd,ha,hb] at o
    have ht := cube_two o e v.toRoot hp (by linarith)
    rw [min_self,show m-3+3-4 = m-3-1 by ring] at ht
    have hv := v.active o.root (twoAt hp) ht (by linarith) (by norm_num) le_rfl
    rw [show m-3-1 = m-4 by ring] at hv
    exact .inl ⟨ha,hl.use hw (by omega) (by linarith) hv⟩
  rw [hd,ha,hb] at o
  exact .inr ⟨ha,v.secondary hw hp o (by linarith) e hr⟩

end Neighbours
end

/-
The sign on the branch closer to a cube root of unity can use a deeper
reading. At dyadic order five the same orientation supports both tariffs.
-/
noncomputable section
namespace Neighbours
open Real Finset OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape
variable {p : ℕ} [Fact p.Prime] {w y t u : PadicAlgCl p} {R : Rate}
  {x m g a b c d r s : ℝ}

lemma Point.deeper (h : Point y t u) (ht : VExact p t 0) (hp : p = 2)
    (hj : JExact (t-1) a d) (ha : 2 < a) (hc : 0 ≤ c) (hc' : c ≤ a-1)
    (hr : 1+r ≤ c) (hr' : 1+r ≤ d) :
    JBound (u^3-1) c r ∨ JBound ((-u)^3-1) c r := by
  have hw := twoAt hp
  have hz : VExact p (u^3) 0 := by simpa using h.vcubed ht
  rw [← h.power3] at hj
  rcases (sign_orders hw hj.val).resolve_left (fun e => by linarith [e.1]) with ⟨_,hu|hu⟩
  · exact .inl (shift_der hj hw hz (hu.bound.mono hc') hc hr hr')
  right
  rw [show (-u)^3 = -(u^3) by ring]
  have he : JExact ((-(u^3))^2-1) a d := by rw [neg_sq]; exact hj
  have hv := hu.neg.bound
  rw [show -(u^3+1) = -(u^3)-1 by ring] at hv
  exact shift_der he hw hz.neg (hv.mono hc') hc hr hr'

lemma Point.better (h : Point y t u) (hw : hex.Root w) (hp : p = 2)
    (h₀ : VExact p t 0) (hj : JExact (t-1) a d) (ha : 2 < a)
    (hr : r ≤ 0) (hd : 1+r ≤ d)
    (hs : R (hex.weightLog true) (a-1) r s) (hb : R (hex.weightLog true) 1 r b) :
    Pair R w u (s+b) := by
  have hu (z : PadicAlgCl p) (hv : JBound (z^3-1) (a-1) r) : Net R w z s :=
    (chart_shallow hw (by omega) hv (by linarith) hr).net
      (by linarith) (by linarith) hs (by linarith)
  have ht (z : PadicAlgCl p) (v : Point y t z) : Net R w z b :=
    v.binary hw hp h₀ hj (by norm_num) le_rfl (by linarith) (by linarith) hd hb
  rcases h.deeper h₀ hp hj ha (by linarith : 0 ≤ a-1) le_rfl (by linarith) hd with h'|h'
  · exact Net.pair (hu _ h') (ht _ h.minus) le_rfl
  exact Net.pair (ht _ h) (hu _ h') (by linarith)

variable {t u : Sheet → PadicAlgCl p}

lemma Family.two_preferred (f : Family y t u) (hw : hex.Root w) (hp : p = 2)
    (e : Entry y x m) (hm : 3 ≤ m) (hm' : m ≤ 4)
    (hs : R (hex.weightLog true) ((6+m)/4-1) (m/2-2) s)
    (hb : R (hex.weightLog true) 1 (m/2-2) b)
    (hg : g ≤ 12*(s+b)) : Earn R w u g := by
  have hx := e.xpos (by linarith)
  subst x
  apply earn_equal _ hg
  intro j
  have v := f.pt j
  have o := orders e v.toRoot
  obtain ⟨hd,ha,hb'⟩ := o.lowTwo e v.toRoot hp (by linarith)
  rw [hd,ha,hb'] at o
  have hv := cube_two o e v.toRoot hp (by linarith)
  rw [min_eq_left (by linarith)] at hv
  exact v.better hw hp o.root hv (by linarith) (by linarith) (by linarith) hs hb

lemma Family.two_five (f : Family y t u) (hw : hex.Root w) (hp : p = 2)
    (e : Entry y x 5) (hr : Lease R (3/2) a) (hg : g ≤ 12*a) : Earn R w u g := by
  have hx := e.xpos (by norm_num)
  subst x
  apply earn_equal _ hg
  intro j
  have v := f.pt j
  have o := orders e v.toRoot
  obtain ⟨hd,ha,hb⟩ := o.lowTwo e v.toRoot hp (by norm_num)
  rw [hd,ha,hb] at o
  have hv := cube_two o e v.toRoot hp (by norm_num)
  apply hr.use hw (by omega) (by norm_num)
  exact v.deeper o.root hp hv (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end Neighbours
end

/-
Pointwise real inequalities for the four dyadic orbits.
-/
noncomputable section
namespace Neighbours
open Real OrderTriple OrderTriple.Column OrderTriple.Energy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Jets
open scoped Classical
variable {p : Nat.Primes} {F : Fontaine p} {s : ℂ_[p]}
    {c d x w a b δ g q : ℝ}

lemma zero_wingPN (hd : (-1) ≤ δ) (hl : (3/16)*1 ≤ x) (hu : x ≤ (3/16)*(5/4)) :
    (7/16) + 0*x ≤ wingPay 2 x (3/4) δ := by
  have he : wingPay 2 x (3/4) δ =
      previousPN 2 x (3/4) δ - x/2 + joint (1/2) (2*x) (3/4) δ / 2 := by
    rw [wingPay,risePay,← lower_plus_upper _ _ _ _ (by norm_num)]
    ring
  rw [he]
  simp only [previousPN,joint,min_def,max_def]
  grind (splits := 16)

lemma zero_risePN (hd : (-1) ≤ δ) (hl : (3/16)*(5/4) ≤ x) (hu : x ≤ (3/16)*(10/7)) :
    0 + (1/2)*x ≤ risePay 2 x (3/4) δ := by
  simp only [risePay,previousPN,min_def,max_def]
  grind (splits := 16)

lemma zero_doublePN (hd : (-1) ≤ δ) (hl : (3/16)*(10/7) ≤ x) (hu : x ≤ (3/16)*(9/5)) :
    (-1/2) + 0*x ≤ doublePay 2 x (3/4) δ := by
  have hh : 0 ≤ diagPN 2 x δ := by
    simp only [diagPN,min_def,max_def]
    grind
  rw [doublePay,lower_plus_upper _ _ _ _ (by norm_num)]
  simp only [joint,min_def]
  grind

lemma zero_threePN (hd : (-1) ≤ δ) (hl : (3/16)*(9/5) ≤ x) (hu : x ≤ (3/16)*2) :
    (-1/2) + (1/2)*x ≤ joint (1/2) x (3/4) δ := by
  simp only [joint,min_def]
  grind (splits := 16)

end Neighbours
end

/-
Pointwise real inequalities for the four dyadic orbits.
-/
noncomputable section
namespace Neighbours
open Real OrderTriple OrderTriple.Column OrderTriple.Energy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Jets
open scoped Classical
variable {p : Nat.Primes} {F : Fontaine p} {s : ℂ_[p]}
    {c d x w a b δ g q : ℝ}

lemma half_wingPN (hd : (-1/2) ≤ δ) (hl : (1/4)*1 ≤ x) (hu : x ≤ (1/4)*(5/4)) :
    (3/4) + 0*x ≤ wingPay 2 x 1 δ := by
  simp only [wingPay,risePay,previousPN,upper,min_def,max_def]
  grind (splits := 16)

lemma half_risePN (hd : (-1/2) ≤ δ) (hl : (1/4)*(5/4) ≤ x) (hu : x ≤ (1/4)*(10/7)) :
    (1/4) + (1/2)*x ≤ risePay 2 x 1 δ := by
  simp only [risePay,previousPN,min_def,max_def]
  grind (splits := 16)

lemma half_doublePN (hd : (-1/2) ≤ δ) (hl : (1/4)*(10/7) ≤ x) (hu : x ≤ (1/4)*(9/5)) :
    (1/4) + 0*x ≤ doublePay 2 x 1 δ := by
  simp only [doublePay,diagPN,upper,min_def,max_def]
  grind (splits := 16)

lemma half_threePN (hd : (-1/2) ≤ δ) (hl : (1/4)*(9/5) ≤ x) (hu : x ≤ (1/4)*2) :
    0 + (1/2)*x ≤ joint (1/2) x 1 δ := by
  simp only [joint,min_def]
  grind (splits := 16)

end Neighbours
end

/-
Pointwise real inequalities for the four dyadic orbits.
-/
noncomputable section
namespace Neighbours
open Real OrderTriple OrderTriple.Column OrderTriple.Energy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Jets
open scoped Classical
variable {p : Nat.Primes} {F : Fontaine p} {s : ℂ_[p]}
    {c d x w a b δ g q : ℝ}

lemma unit_wingPN (hd : 0 ≤ δ) (hl : (1/4)*1 ≤ x) (hu : x ≤ (1/4)*(5/4)) :
    (3/4) + 0*x ≤ wingPay 2 x 1 δ := by
  simp only [wingPay,risePay,previousPN,upper,min_def,max_def]
  grind (splits := 16)

lemma unit_risePN (hd : 0 ≤ δ) (hl : (1/4)*(5/4) ≤ x) (hu : x ≤ (1/4)*(10/7)) :
    (1/2) + (1/2)*x ≤ risePay 2 x 1 δ := by
  simp only [risePay,previousPN,min_def,max_def]
  grind (splits := 16)

lemma unit_doublePN (hd : 0 ≤ δ) (hl : (1/4)*(10/7) ≤ x) (hu : x ≤ (1/4)*(9/5)) :
    (1/2) + (1/2)*x ≤ doublePay 2 x 1 δ := by
  simp only [doublePay,diagPN,upper,min_def,max_def]
  grind (splits := 16)

lemma unit_threePN (hd : 0 ≤ δ) (hl : (1/4)*(9/5) ≤ x) (hu : x ≤ (1/4)*2) :
    (1/2) + (1/2)*x ≤ joint (1/2) x 1 δ := by
  simp only [joint,min_def]
  grind (splits := 16)

end Neighbours
end

/-
Explicit dyadic payments for derivative orders minus one, minus a half and zero.
-/
noncomputable section
namespace Neighbours
open Real OrderTriple OrderTriple.Column OrderTriple.Energy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Jets
open scoped Classical
variable {p : Nat.Primes} {F : Fontaine p} {s : ℂ_[p]}
    {c d x w a b δ g q : ℝ}

lemma log54PN : log (5/4) = log 5-2*log 2 := by
  rw [log_div (by norm_num) (by norm_num),log4]

lemma log95PN : log (9/5) = 2*log 3-log 5 := by
  rw [log_div (by norm_num) (by norm_num),show (9:ℝ)=3^2 by norm_num,log_pow,Nat.cast_ofNat]

lemma pay2_zero (hp : p.val = 2) (hs : VBound p s (3/4)) (hδ : DerivAt F s (3/4) δ)
    (he : (-1) ≤ δ) :
    PayPN F s .D (3/16) (11/9*(-0.0029366) + fee true*(3/16)) := by
  have hh := fee_short
  refine envelope2PN hp hs (by norm_num) (by norm_num) (by norm_num) (by linarith) (coverPlanPN2
    (f:=linearRead (7/16) 0 (3/16))
    (r:=linearRead 0 (1/2) (3/16))
    (u:=linearRead (-1/2) 0 (3/16))
    (v:=linearRead (-1/2) (1/2) (3/16))
    hp ?_ ?_ ?_ ?_ ?_)
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact wingPN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact zero_wingPN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact risePN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact zero_risePN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact doublePN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact zero_doublePN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact pair_singlePN hs hδ (by linarith) (by linarith)
      (by rw [hp,Nat.cast_ofNat]; exact zero_threePN he hx hx')
  rw [amount_read,amount_read,amount_read,amount_read,log54PN,log95PN,log_midPN]
    <;> norm_num
  linarith only [hh,lxPN7.1,lxPN7.2,log_five_gt_d9,log_five_lt_d9,log_two_gt_d9,log_two_lt_d9,
    log_three_gt_d9,log_three_lt_d9]

lemma bid2_zero (hp : p.val = 2) : Bid p (fee true) (3/4) (-1) (-0.0029366) := by
  intro t hj _ _
  refine ⟨(3/16),by norm_num,fun F => ?_⟩
  obtain ⟨δ,he,hδ⟩ := choose_deriv F (deriv_val F hj) (3/4)
  exact pay2_zero hp hj.val.coe hδ he

lemma pay2_half (hp : p.val = 2) (hs : VBound p s 1) (hδ : DerivAt F s 1 δ)
    (he : (-1/2) ≤ δ) :
    PayPN F s .D (1/4) (11/9*0.1824482 + fee true*(1/4)) := by
  have hh := fee_short
  refine envelope2PN hp hs (by norm_num) (by norm_num) (by norm_num) (by linarith) (coverPlanPN2
    (f:=linearRead (3/4) 0 (1/4))
    (r:=linearRead (1/4) (1/2) (1/4))
    (u:=linearRead (1/4) 0 (1/4))
    (v:=linearRead 0 (1/2) (1/4))
    hp ?_ ?_ ?_ ?_ ?_)
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact wingPN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact half_wingPN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact risePN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact half_risePN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact doublePN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact half_doublePN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact pair_singlePN hs hδ (by linarith) (by linarith)
      (by rw [hp,Nat.cast_ofNat]; exact half_threePN he hx hx')
  rw [amount_read,amount_read,amount_read,amount_read,log54PN,log95PN,log_midPN]
    <;> norm_num
  linarith only [hh,lxPN7.1,lxPN7.2,log_five_gt_d9,log_five_lt_d9,log_two_gt_d9,log_two_lt_d9,
    log_three_gt_d9,log_three_lt_d9]

lemma bid2_half (hp : p.val = 2) : Bid p (fee true) 1 (-1/2) 0.1824482 := by
  intro t hj _ _
  refine ⟨(1/4),by norm_num,fun F => ?_⟩
  obtain ⟨δ,he,hδ⟩ := choose_deriv F (deriv_val F hj) 1
  exact pay2_half hp hj.val.coe hδ he

lemma pay2_unit (hp : p.val = 2) (hs : VBound p s 1) (hδ : DerivAt F s 1 δ)
    (he : 0 ≤ δ) :
    PayPN F s .D (1/4) (11/9*0.2788119 + fee true*(1/4)) := by
  have hh := fee_short
  refine envelope2PN hp hs (by norm_num) (by norm_num) (by norm_num) (by linarith) (coverPlanPN2
    (f:=linearRead (3/4) 0 (1/4))
    (r:=linearRead (1/2) (1/2) (1/4))
    (u:=linearRead (1/2) (1/2) (1/4))
    (v:=linearRead (1/2) (1/2) (1/4))
    hp ?_ ?_ ?_ ?_ ?_)
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact wingPN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact unit_wingPN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact risePN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact unit_risePN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact doublePN hs hδ (by linarith) (by rw [hp,Nat.cast_ofNat]; linarith)
      (by rw [hp,Nat.cast_ofNat]; exact unit_doublePN he hx hx')
  · refine segment_read (by norm_num) (by norm_num) (by norm_num) (fun x hx hx' => ?_)
    exact pair_singlePN hs hδ (by linarith) (by linarith)
      (by rw [hp,Nat.cast_ofNat]; exact unit_threePN he hx hx')
  rw [amount_read,amount_read,amount_read,amount_read,log54PN,log95PN,log_midPN]
    <;> norm_num
  linarith only [hh,lxPN7.1,lxPN7.2,log_five_gt_d9,log_five_lt_d9,log_two_gt_d9,log_two_lt_d9,
    log_three_gt_d9,log_three_lt_d9]

lemma bid2_unit (hp : p.val = 2) : Bid p (fee true) 1 0 0.2788119 := by
  intro t hj _ _
  refine ⟨(1/4),by norm_num,fun F => ?_⟩
  obtain ⟨δ,he,hδ⟩ := choose_deriv F (deriv_val F hj) 1
  exact pay2_unit hp hj.val.coe hδ he

end Neighbours
end

/-
An upper bound for payments on the deeper dyadic charts.
-/
noncomputable section
namespace Neighbours
open Real OrderTriple OrderTriple.Column OrderTriple.Energy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Jets
open scoped Classical
variable {p : Nat.Primes} {F : Fontaine p} {s : ℂ_[p]}
    {c d x w a b δ g q : ℝ}

lemma envelope_deep (hp : p.val = 2) (hs : VBound p s c) (hc : 5/4 ≤ c)
    (hw : 0 ≤ w) (hw' : w ≤ 1/2) (hg : g ≤ 3/4)
    (h : PlanPN F s .D w 1 p.val g) : PayPN F s .D w g := by
  refine ⟨⟨h⟩,fun r hr _ _ => ?_⟩
  have hb : scalarPN .D p = 143/180 := by
    norm_num [scalarPN,overlapPN,hp,intersection,LPN,MPN,HPN]
  have hl := hr.bound_iff.mp hs
  rw [hb,R_valPN]
  have ha := mul_le_mul_of_nonneg_right base_upperPN hw
  have ht := mul_nonneg (Mass.base_nonnegPS .D) hw
  constructor <;> linarith

end Neighbours
end
