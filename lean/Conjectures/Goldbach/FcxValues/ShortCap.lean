import Conjectures.Goldbach.FcxValues.ShortOddTotal
import Conjectures.Goldbach.FcxValues.ShortArithmetic

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.ShortCap.
-/

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.DyadMark with distinct profile names.
At the dyadic place the two long directions coincide modulo two.
We retain the exact derivative loss after separating the directions.
-/
noncomputable section
namespace LargeProfile
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real

section
variable {p : ℕ} [Fact p.Prime] {t b s : PadicAlgCl p} {k m d f : ℝ}

lemma separated (h2 : VExact p (2 : PadicAlgCl p) 1)
    (hb : VExact p (t^2-1) (1+k)) :
    VBound p (t-1) k ∨ VBound p (t+1) k := by
  rw [show t^2-1=(t-1)*(t+1) by ring] at hb
  have hh := mul_ne_zero_iff.mp hb.ne
  have hl := val hh.1
  have hr := val hh.2
  have he := (hl.mul hr).unique hb
  have ht : VExact p ((t+1)-(t-1)) 1 := by rw [show t+1-(t-1)=2 by ring]; exact h2
  rw [hl.bound_iff,hr.bound_iff]
  rcases eq_or_ne (padVal (t+1)) (padVal (t-1)) with h|h
  · have hv := ht.bound_iff.mp (hr.bound.sub (h ▸ hl.bound : VBound p (t-1) (padVal (t+1))))
    left
    linarith
  have hd := ht.unique (hr.sub_of_ne hl h)
  rcases le_total (padVal (t+1)) (padVal (t-1)) with g|g
  · rw [min_eq_left g] at hd
    left
    linarith
  rw [min_eq_right g] at hd
  right
  linarith

lemma shift_jet (h2 : VExact p (2 : PadicAlgCl p) 1) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hb : JExact b (1+k) (1+k-m)) (hs : VBound p s k)
    (he : s^2+2*s=b*(s+1)) : JBound s k (k-m) := by
  have ht : VExact p (s+1) 0 := by
    rw [add_comm]
    exact VExact.one.add_of_lt hs (by linarith)
  have hv := (h2.mul ht).sub_of_lt hb.val.bound (by linarith)
  refine ⟨hs,fun j => ?_⟩
  have h₁ := (j.proxy hs).pow 2
  have h₂ : j.Proxy (2:PadicAlgCl p) 0 0 := by simpa using constant (p:=p) j 2
  have h₃ := (h₁.mono (show k ≤ (2:ℕ)*k by norm_num; linarith)).add
    ((h₂.mul (j.proxy hs)).mono (show k ≤ 0+k by linarith))
  have h₄ := (j.proxy hb.val.bound).mul
    ((j.proxy (hs.mono (show 0 ≤ k by linarith))).add Jet.Proxy.one)
  have hu := h₃.err.mono (show 1+k-m ≤ k by linarith)
  rw [he] at hu
  have hz := h₄.err.mono (show 1+k-m ≤ 1+k+0 by linarith)
  have hl := (ht.coe.bound.mul (hb.der j)).mono (show 1+k-m ≤ 0+(1+k-m) by linarith)
  refine cancel hv.coe (((hz.sub hu).add hl).congr ?_) (by linarith)
  simp only [PadicComplex.coe_eq,map_mul,map_add,map_sub,map_one,map_ofNat]
  norm_num
  ring

end

variable {p : Nat.Primes} {t b : PadicAlgCl p.val} {k m : ℝ}

lemma shifted_chart (ht : t ≠ 0) (h2 : VExact p.val (2 : PadicAlgCl p.val) 1)
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hb : JExact b (1+k) (1+k-m))
    (he : t^2-1=b*t) : Chart (p:=p) t (log 2/2) k (k-m) ∧ VExact p.val t 0 := by
  have hv := unit_mark ht hb.val he (by linarith)
  have hx : VExact p.val (t^2-1) (1+k) := by rw [he]; simpa using hb.val.mul hv
  refine ⟨?_,hv⟩
  rcases separated h2 hx with g|g
  · exact Chart.right (shift_jet h2 hk hm hb g (by linear_combination he))
  have hh := shift_jet h2 hk hm hb.neg g.neg (by linear_combination he)
  exact Chart.left (by simpa using hh.neg)

end LargeProfile
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.DyadRates with distinct profile names.
Estimates at the prime two. The contact at the long direction has a
different derivative cost for the first positive cube valuation.
-/
noncomputable section
namespace LargeProfile.Dyad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real
open OrderTriple OrderTriple.Column Spectral Jets

def score (h k : ℝ) := 0.18061*k - 0.09266*min 0 h - 0.30

variable {p : Nat.Primes} {t : PadicAlgCl p.val} {c k h d : ℝ}

lemma joint_gain (hp : p.val = 2) (ht : Chart (p:=p) t c k d)
    (hk : 0 ≤ k) (hd : d ≤ 0) (hb : 1/2+d ≤ k/2) :
    Gain p t (1/7 + 3/7*d) := by
  refine ht.dyad hp hk ?_
  have hv : d+1/2 ≤ joint (1/2) 0 k d := by
    simp only [joint,le_min_iff]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  rw [min_eq_right hd]
  linarith

lemma short_low (hp : p.val = 2) (ht : Chart (p:=p) t 0 (1/2) (1/2-5/4))
    (ht' : |padVal t| = 1/2) : Net p t (score (-3/4) (-3/2)) := by
  rw [Net,ht',score]
  apply (joint_gain hp ht (by norm_num) (by norm_num) (by norm_num)).mono
  norm_num

lemma short_high (ht : Chart (p:=p) t 0 c (c-1)) (ht' : |padVal t| = c)
    (hc : c = -1-2*h) (hh : h ≤ -3/2) : Net p t (score h (2*h)) := by
  rw [Net,ht',score,min_eq_right (by linarith)]
  by_cases hg : 6 ≤ c
  · exact (ht.short (by linarith) (by linarith)).mono (by linarith)
  by_cases he : 3 ≤ c
  · exact (ht.short3 (by linarith) (by linarith)).mono (by linarith)
  exact (ht.short2 (by linarith) (by linarith)).mono (by linarith)

lemma long_low (hp : p.val = 2)
    (ht : Chart (p:=p) t (log 2/2) (9/4) (9/4-9/4)) (hv : VExact p.val t 0) :
    Net p t (score (1/2) (9/4)) := by
  exact ((joint_gain hp ht (by norm_num) (by norm_num) (by norm_num)).net hv).mono
    (by norm_num [score])

lemma long_high (ht : Chart (p:=p) t (log 2/2) k (k-3/2))
    (hv : VExact p.val t 0) (hk : 3 ≤ k) : Net p t (score (1/2) k) := by
  rw [score,min_eq_left (by norm_num)]
  by_cases he : 9/2 ≤ k
  · exact ((ht.long (by linarith) (by linarith)).net hv).mono (by linarith)
  exact ((ht.long2 (by linarith) (by linarith)).net hv).mono (by linarith)

end LargeProfile.Dyad
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.DyadDepth with distinct profile names.
Newton polygon at the prime two, derived directly by valuations.
-/
noncomputable section
namespace LargeProfile.Dyad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
variable {p : ℕ} [Fact p.Prime] {Y a e : PadicAlgCl p}
    {x y n h k b : ℝ}

lemma lower_at_half (h2 : VExact p (2 : PadicAlgCl p) 1)
    (ha : VExact p a (1/2)) : VBound p (A a) 1 := by
  have hx := (ha.pow 2).bound
  norm_num at hx
  exact (hx.sub ((h2.mul ha).bound.mono (by norm_num))).add h2.bound

lemma below (u : Entry Y x y n) (v : Point Y a e)
    (h2 : VExact p (2 : PadicAlgCl p) 1) (h3 : VExact p (3 : PadicAlgCl p) 0)
    (ha : VExact p a h) (hA : VExact p (A a) k) (hB : VExact p (B a) b)
    (hh : h < 1/2) :
    k = 2*h ∧ n = 0 ∧ (h = 0 ∧ y = 0 ∧ b = 0 ∨
      0 < y ∧ (h = -3/4 ∨ h ≤ -3/2)) := by
  have hk := hA.unique (vA_small h2 zero_le_one ha (by linarith))
  have he := equation u v ha hA hB
  refine ⟨hk,?_⟩
  by_cases hg : -2 < h
  · have hb := hB.unique (vB_right h2 h3 ha hA (by linarith))
    have hn : n = 0 := by
      rcases u.n0.eq_or_lt with g|g
      · exact g.symm
      linarith [(u.at_n g).2,u.high g]
    refine ⟨hn,?_⟩
    rcases u.sy with g|g|g|g
    · exact .inl ⟨by linarith,g,by linarith⟩
    · exact .inr ⟨by linarith,.inl (by linarith)⟩
    · exact .inr ⟨by linarith,.inr (by linarith)⟩
    linarith
  have hb := vB_lower h2 h3 ha hA hB
  rw [min_eq_left (by linarith)] at hb
  have hy : 0 < y := by linarith [u.n0]
  exact ⟨(u.at_y hy).2,.inr ⟨hy,.inr (by linarith)⟩⟩

lemma middle (u : Entry Y x y n) (v : Point Y a e)
    (h2 : VExact p (2 : PadicAlgCl p) 1) (h3 : VExact p (3 : PadicAlgCl p) 0)
    (ha : VExact p a (1/2)) (hA : VExact p (A a) k) (hB : VExact p (B a) b) :
    n = 0 ∧ (k = 3/2 ∧ b = 3/2 ∧ y = 0 ∨ 0 < y ∧ (k = 9/4 ∨ 3 ≤ k)) := by
  have hk := hA.bound_iff.mp (lower_at_half h2 ha)
  have he := equation u v ha hA hB
  have hb := vB_lower h2 h3 ha hA hB
  have hb' : 1 ≤ b := le_trans (le_min (by norm_num) (by linarith)) hb
  have hn : n = 0 := by
    rcases u.n0.eq_or_lt with g|g
    · exact g.symm
    linarith [(u.at_n g).2,u.high g]
  refine ⟨hn,?_⟩
  by_cases hd : k < 7/2
  · have hq := hB.unique (vB_right h2 h3 ha hA (by linarith))
    rcases u.sy with g|g|g|g
    · exact .inl ⟨by linarith,by linarith,g⟩
    · exact .inr ⟨by linarith,.inl (by linarith)⟩
    · exact .inr ⟨by linarith,.inr (by linarith)⟩
    linarith
  exact .inr ⟨by linarith,.inr (by linarith)⟩

lemma above (u : Entry Y x y n) (v : Point Y a e)
    (h2 : VExact p (2 : PadicAlgCl p) 1) (h3 : VExact p (3 : PadicAlgCl p) 0)
    (ha : VExact p a h) (hA : VExact p (A a) k) (hB : VExact p (B a) b)
    (hh : 1/2 < h) : k = 1 ∧ b = 1 ∧ 0 < n ∧ 12*h=n+4 := by
  have hk := hA.unique (vA_large h2 ha (by linarith) (by linarith))
  have hb := hB.unique (vB_right h2 h3 ha hA (by linarith))
  have he := equation u v ha hA hB
  have hn : 0 < n := by linarith [u.y0]
  exact ⟨hk,by linarith,hn,by linarith [(u.at_n hn).2]⟩

end LargeProfile.Dyad
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.DyadCube with distinct profile names.
The two sets of roots above an even cube. The intermediate coordinate
has a noncritical derivative over the whole range used here.
-/
noncomputable section
namespace LargeProfile.Dyad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real

section
variable {p : ℕ} [Fact p.Prime] {Y a e : PadicAlgCl p} {x y n h k m : ℝ}

lemma derivative_W (u : Entry Y x y n) (v : Point Y a e)
    (h2 : VExact p (2 : PadicAlgCl p) 1)
    (ha : VExact p a h) (hA : VExact p (A a) k)
    (hd : 2*1+3*h-k < 2) (hm : 1 ≤ m) (hm' : 2*1+3*h-k ≤ m-1) :
    JExact (W a) (2*1+3*h-k) (2*1+3*h-k-m) := by
  have hw := vW h2 ha hA
  have hB := val (v.ne u.cube.val.ne).2
  have hf := vW27 hA hB
  have h27 : VBound p (27 : PadicAlgCl p) 0 := by simpa using numer (p:=p) 27
  have hl := hf.bound_iff.mp (hw.bound.sub_min h27)
  have hl' : 2*1+3*h-k-m+1 ≤ min (2*1+3*h-k) 0 := le_min (by linarith) (by linarith)
  exact jet_quartic h2 u.ratY hw hf (v.quartic hA.ne) (by linarith)
    (by linarith) (le_min (by linarith) (by linarith))

lemma L_half (h2 : VExact p (2 : PadicAlgCl p) 1)
    (ha : VExact p a (1/2)) (hA : VExact p (A a) k) (hk : 3/2 < k) :
    VExact p (L a) (3/2) := by
  have he : L a = -(2*a)+(A a+4) := by unfold L A; ring
  rw [he]
  have ht := (h2.mul ha).neg.add_of_lt (hA.bound.add_min (v4 h2).bound)
    (lt_min (by linarith) (by norm_num))
  exact align ht rfl (by norm_num)

lemma long_jet (u : Entry Y x y n) (v : Point Y a e)
    (h2 : VExact p (2 : PadicAlgCl p) 1)
    (ha : VExact p a (1/2)) (hA : VExact p (A a) k)
    (hk : 9/4 ≤ k) (hm : 3/2 ≤ m) (hm' : 9/2 ≤ k+m) :
    JExact (A a) k (k-m) := by
  have hj := derivative_W (m:=m) u v h2 ha hA (by linarith) (by linarith) (by linarith)
  exact pull_A h2 ha hA (L_half h2 ha hA (by linarith)) hj (by norm_num)
    hm (by linarith) (by linarith) le_rfl

lemma short_jet (u : Entry Y x y n) (v : Point Y a e)
    (h2 : VExact p (2 : PadicAlgCl p) 1)
    (ha : VExact p a h) (hA : VExact p (A a) (2*h))
    (hh : h < 0) (hm : 1 ≤ m) (hm' : 2+h ≤ m) :
    JExact (A a) (2*h) (2*h-m) := by
  have hj := derivative_W (m:=m+1) u v h2 ha hA (by linarith) (by linarith) (by linarith)
  simpa using pull_small h2 zero_le_one ha hh hA hj (by linarith) (by linarith)
end

variable {p : Nat.Primes} {Y a e i : PadicAlgCl p.val} {x y n h k : ℝ}

lemma at_low (u : Entry Y x y n) (v : Point Y a e) (hi : i^2 = -1)
    (hp : p.val = 2) (h2 : VExact p.val (2 : PadicAlgCl p.val) 1)
    (ha : VExact p.val a h) (hA : VExact p.val (A a) (2*h))
    (hh : h = -3/4 ∨ h ≤ -3/2) : Net p (mark i a e) (score h (2*h)) := by
  have ht := mark_ne hi v.aux
  have he := mark_relation hi v.aux
  rcases hh with hh|hh
  · have hj := short_jet (m:=5/4) u v h2 ha hA (by linarith) (by norm_num) (by linarith)
    have hc := j_coefficient h2 hi hj (by norm_num)
    rw [show 1+2*h=-(1/2) by linarith] at hc
    rw [show 2*h= -3/2 by linarith,hh]
    obtain ⟨g,q⟩ := short_chart (p:=p) ht hc he (by norm_num) (by norm_num)
    exact short_low hp g q
  have hj := short_jet (m:=1) u v h2 ha hA (by linarith) le_rfl (by linarith)
  have hc := j_coefficient h2 hi hj le_rfl
  rw [show 1+2*h= -(-1-2*h) by ring] at hc
  obtain ⟨g,q⟩ := short_chart (p:=p) ht hc he (by linarith) zero_le_one
  exact short_high g q rfl hh

lemma at_mid (u : Entry Y x y n) (v : Point Y a e) (hi : i^2 = -1)
    (hp : p.val = 2) (h2 : VExact p.val (2 : PadicAlgCl p.val) 1)
    (ha : VExact p.val a (1/2)) (hA : VExact p.val (A a) k)
    (hk : k = 9/4 ∨ 3 ≤ k) : Net p (mark i a e) (score (1/2) k) := by
  have ht := mark_ne hi v.aux
  have he := mark_relation hi v.aux
  rcases hk with rfl|hk
  · have hj := long_jet (m:=9/4) u v h2 ha hA le_rfl (by norm_num) (by norm_num)
    have hc := j_coefficient h2 hi hj (by norm_num)
    obtain ⟨g,q⟩ := shifted_chart (p:=p) ht h2 (by norm_num) (by norm_num) hc he
    exact long_low hp g q
  have hj := long_jet (m:=3/2) u v h2 ha hA (by linarith) le_rfl (by linarith)
  have hc := j_coefficient h2 hi hj (by norm_num)
  obtain ⟨g,q⟩ := shifted_chart (p:=p) ht h2 (by linarith) (by norm_num) hc he
  exact long_high g q hk

end LargeProfile.Dyad
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.DyadPole with distinct profile names.
Even high powers. An extra quarter in the derivative loss is only
needed at the first possible positive valuation.
-/
noncomputable section
namespace LargeProfile.Dyad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real

section
variable {p : ℕ} [Fact p.Prime] {Y a e : PadicAlgCl p} {x y n h k t : ℝ}

lemma derivative_A (h2 : VExact p (2 : PadicAlgCl p) 1)
    (ha : JExact a h t) (hh : 0 ≤ h)
    (hA : VExact p (A a) k) (ht : t ≤ -1) :
    JExact (A a) k (t+1) := by
  refine ⟨hA,fun j => ?_⟩
  have hu := ha.val.bound.mono hh
  have he := (h2.bound.mul (hu.sub VExact.one.bound)).coe
  exact ((A_proxy j hu le_rfl).der_iff (by linarith)).mpr
    ((he.mul (ha.der j)).mono (by linarith))

lemma pole_a (u : Entry Y x y n) (v : Point Y a e)
    (h2 : VExact p (2 : PadicAlgCl p) 1) (h3 : VExact p (3 : PadicAlgCl p) 0)
    (ha : VExact p a h) (hA : VExact p (A a) 1)
    (hB : VExact p (B a) 1) (hh : 1 < h) : JExact a h (h-3) := by
  have hw := vW h2 ha hA
  have hc : VExact p (108:PadicAlgCl p) 2 :=
    align ((v4 h2).mul (v27 h3)) (by norm_num) (by norm_num)
  have hv : VExact p (W a - 108) 2 := by
    rw [sub_eq_add_neg,add_comm]
    exact hc.neg.add_of_lt hw.bound (by linarith)
  have hj := through_quartic h2 u.ratY hw (vW27 hA hB) (v.quartic hA.ne) hv
    (l:=-1) (by norm_num) (le_min (by linarith) (by norm_num))
  have hL : VExact p (L a) 1 := by
    rw [show L a=A a+(4-2*a) by unfold L A; ring]
    exact hA.add_of_lt ((v4 h2).bound.sub_min (h2.mul ha).bound)
      (lt_min (by norm_num) (by linarith))
  rw [show -1+(2*1+3*h-1)-2=(2*1+3*h-1)-3 by ring] at hj
  exact pull_ratio h2 ha hA hL hj le_rfl (by linarith) (by norm_num)
    (by norm_num) (by norm_num)

end

def pole (n : ℝ) : ℝ := if n=11 then -(5/28) else -(1/7)

variable {p : Nat.Primes} {Y a e i : PadicAlgCl p.val} {x y n h t : ℝ}

lemma half_score (hi : i^2 = -1) (he : e^2 = M a)
    (hp : p.val = 2) (h2 : VExact p.val (2 : PadicAlgCl p.val) 1)
    (ht : t ≤ 0) {k : ℝ} (hk : 1 ≤ k) (hA : JExact (A a) k t) :
    Net p (mark i a e) (1/7+3/7*t) := by
  have hh := exactJet hA (by rfl : A a = A a) (by rfl : k=k)
    (show k-(k-t)=t by ring)
  have hc := j_coefficient h2 hi hh (by linarith)
  obtain ⟨g,q⟩ := shifted_chart (p:=p) (mark_ne hi he) h2 hk (by linarith) hc
    (mark_relation hi he)
  rw [show k-(k-t)=t by ring] at g
  exact (joint_gain hp g (by linarith) ht (by linarith)).net q

lemma at_pole (u : Entry Y x y n) (v : Point Y a e) (hi : i^2 = -1)
    (hp : p.val = 2) (h2 : VExact p.val (2 : PadicAlgCl p.val) 1)
    (h3 : VExact p.val (3 : PadicAlgCl p.val) 0)
    (ha : VExact p.val a h) (hA : VExact p.val (A a) 1)
    (hB : VExact p.val (B a) 1) (hn : 0 < n) (hh : 12*h = n+4) :
    Net p (mark i a e) (pole n) := by
  have hj := pole_a u v h2 h3 ha hA hB (by linarith [u.high hn])
  by_cases he : n=11
  · have hv := derivative_A h2 (hj.mono (show -7/4 ≤ h-3 by linarith))
      (by linarith) hA (by norm_num)
    exact (half_score (p:=p) hi v.aux hp h2 (by norm_num) le_rfl hv).mono (by norm_num [pole,he])
  have hg : 12 ≤ n := by rcases u.sn with g|g|g <;> first | contradiction | linarith
  have hv := derivative_A h2 (hj.mono (show -5/3 ≤ h-3 by linarith))
    (by linarith) hA (by norm_num)
  exact (half_score (p:=p) hi v.aux hp h2 (by norm_num) le_rfl hv).mono (by norm_num [pole,he])

end LargeProfile.Dyad
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.SquareJet with distinct profile names.
The differential system in a and e above the square. The determinant
has a particularly simple expression in terms of B.
-/
noncomputable section
namespace LargeProfile.Dyad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

section
variable {K : Type*} [Field K]
def L' (a : K) := 2*a-4
def C' (a : K) := 3*a^2-27*(2*(a-1))
def Z' (a : K) := L a*C' a + C a*L' a
def F (a e S : K) := e*Z' a-S*6*a^5

lemma determinant {a e S : K} (he : e^2=M a) (hs : e*Z a = S*a^6) :
    (e*F a e S + (a-1)*Z a)*a = 2*B a^2 := by
  rw [F,show (e*(e*Z' a-S*6*a^5)+(a-1)*Z a)*a =
      e^2*(a*Z' a-6*Z a)+a*(a-1)*Z a+6*e*(e*Z a-S*a^6) by ring,he,hs]
  unfold Z' L' C' M B Z L C A
  ring
end

variable {p : ℕ} [Fact p.Prime] {a e S : PadicAlgCl p} {m y r f h z : ℝ}

lemma L_proxy (j : Jet p) (ha : VBound p a 0) : j.Proxy (L a) (↑(L' a)*j.D a) 0 := by
  have h4 : j.Proxy (4 : PadicAlgCl p) 0 0 := by simpa using constant (p:=p) j 4
  have h6 : j.Proxy (6 : PadicAlgCl p) 0 0 := by simpa using constant (p:=p) j 6
  have ht := (j.proxy ha).pow 2
  simp only [mul_zero] at ht
  have hq := (h4.mul (j.proxy ha))
  simp only [add_zero] at hq
  unfold L
  convert (ht.sub hq).add h6 using 1
  simp only [L',PadicComplex.coe_eq,map_mul,map_sub,map_ofNat]
  norm_num
  ring

lemma C_proxy (j : Jet p) (ha : VBound p a 0) : j.Proxy (C a) (↑(C' a)*j.D a) 0 := by
  have h27 : j.Proxy (27 : PadicAlgCl p) 0 0 := by simpa using constant (p:=p) j 27
  have ht := (j.proxy ha).pow 3
  simp only [mul_zero] at ht
  have hq := h27.mul (A_proxy j ha le_rfl)
  simp only [mul_zero,add_zero] at hq
  unfold C
  convert ht.sub hq using 1
  simp only [C',PadicComplex.coe_eq,map_mul,map_pow,map_sub,map_one,map_ofNat]
  norm_num
  ring

lemma Z_error (j : Jet p) (ha : VBound p a 0) (hL : VBound p (L a) r)
    (hC : VBound p (C a) r) (hr : 0 ≤ r) :
    VBound p (j.D (Z a) - ↑(Z' a)*j.D a) r := by
  have hb := (j.mul_err hL hC).mono (show r ≤ r+r by linarith)
  have hc := (hL.coe.mul (C_proxy j ha).err).mono (show r ≤ r+0 by linarith)
  have hl := (hC.coe.mul (L_proxy j ha).err).mono (show r ≤ r+0 by linarith)
  apply ((hb.add hc).add hl).congr
  simp only [Z,Z',PadicComplex.coe_eq,map_mul,map_add]
  ring

lemma de (j : Jet p) (ha : VBound p a 0) (he : VBound p e 0)
    (h2 : VExact p (2 : PadicAlgCl p) 1) (he' : e^2=M a) :
    VBound p (↑e*j.D e-↑(a-1)*j.D a) (-1) := by
  have hx := (j.proxy he).pow 2
  have ha' := A_proxy j ha le_rfl
  simp only [mul_zero] at hx ha'
  have hz := (ha'.add Jet.Proxy.one).err
  rw [show A a+1=M a by unfold M A; ring,← he'] at hz
  refine cancel h2.coe ((hz.sub hx.err).congr ?_) (by norm_num)
  simp only [PadicComplex.coe_eq,map_mul,map_ofNat]
  norm_num
  ring

lemma ds (j : Jet p) (ha : VExact p a h) (he : VBound p e 0)
    (hZ : VBound p (Z a) r) (hZ' : VBound p (j.D (Z a) - ↑(Z' a)*j.D a) r)
    (hS : JExact S f m) (hs : e*Z a = S*a^6)
    (hl : r ≤ m+6*h) :
    VBound p (↑(Z a)*j.D e+↑(F a e S)*j.D a) r := by
  have h₁ := solve_power hS.val.bound ha.bound (hS.der j) (j.proxy ha.bound).err
    (numer (p:=p) 6) (l:=r) (by norm_num; linarith [hS.le])
    (by norm_num; linarith) (by norm_num; linarith [hS.le])
  have h₂ := j.mul_err he hZ
  have h₃ := he.coe.mul hZ'
  rw [hs] at h₂
  simp only [zero_add] at h₂ h₃
  apply ((h₁.sub h₂).sub h₃).congr
  simp only [F,PadicComplex.coe_eq,map_mul,map_pow,map_sub,map_ofNat]
  norm_num
  ring

end LargeProfile.Dyad
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.SquareSolve with distinct profile names.
Solving the derivative system by its determinant.
-/
noncomputable section
namespace LargeProfile.Dyad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

variable {p : ℕ} [Fact p.Prime] {Y a e S : PadicAlgCl p} {x y n h b r z q m : ℝ}

lemma viaSquare (u : Entry Y x y n) (v : Point Y a e)
    (h2 : VExact p (2 : PadicAlgCl p) 1) (hx : 2 ≤ x) (hn : n=0) :
    ∃ S, JExact S ((x-n)/2) (-1) ∧ e*Z a = S*a^6 := by
  have he : (e*Z a/a^6)^2 = 1-Y := by
    rw [div_pow,v.square,← pow_mul,show 6*2=12 by rfl,
      mul_div_cancel_right₀ _ (pow_ne_zero _ v.nz)]
  exact ⟨_,u.square_root he h2 (by unfold toll; split <;> linarith),
    (div_mul_cancel₀ _ (pow_ne_zero _ v.nz)).symm⟩

lemma solve_a (h2 : VExact p (2 : PadicAlgCl p) 1) (ha : VExact p a h)
    (hB : VExact p (B a) b) (he : VBound p e q) (he' : e^2=M a) (hs : e*Z a=S*a^6)
    (hZ : VBound p (Z a) z)
    (hE : ∀ j : Jet p, VBound p (↑e*j.D e-↑(a-1)*j.D a) (-1))
    (hF : ∀ j : Jet p, VBound p (↑(Z a)*j.D e+↑(F a e S)*j.D a) r)
    (ht : 1+2*b+m ≤ min (q+r) (z+ -1)+h) : JExact a h m := by
  refine ⟨ha,fun j => ?_⟩
  have h₁ := he.coe.mul (hF j)
  have h₂ := hZ.coe.mul (hE j)
  have hv := (h2.mul (hB.pow 2)).coe
  have hb := (h₁.sub_min h₂).mul ha.coe.bound
  refine cancel hv (hb.congr ?_) (by simpa using ht)
  rw [← determinant he' hs]
  simp only [PadicComplex.coe_eq,map_mul,map_add]
  ring

lemma solve_e (h2 : VExact p (2 : PadicAlgCl p) 1) (ha : VExact p a 0)
    (hB : VExact p (B a) 0) (he : VBound p e (1/2)) (he' : e^2=M a)
    (hs : e*Z a=S*a^6) (hu : VBound p (a-1) (1/2)) (hF : VBound p (F a e S) (1/2))
    (hE : ∀ j : Jet p, VBound p (↑e*j.D e-↑(a-1)*j.D a) (-1))
    (hR : ∀ j : Jet p, VBound p (↑(Z a)*j.D e+↑(F a e S)*j.D a) (-1)) :
    JBound e (1/2) (-3/2) := by
  refine ⟨he,fun j => ?_⟩
  have h₁ := hu.coe.mul (hR j)
  have h₂ := hF.coe.mul (hE j)
  have hv := (h2.mul (hB.pow 2)).coe
  have hb := (h₁.add h₂).mul ha.coe.bound
  refine cancel hv (hb.congr ?_) (by norm_num)
  rw [← determinant he' hs]
  simp only [PadicComplex.coe_eq,map_mul,map_add]
  ring

lemma F_bound (ha : VBound p a 0) (he : VBound p e (1/2)) (hs : VBound p S (1/2)) :
    VBound p (F a e S) (1/2) := by
  have h2 : VBound p (2 : PadicAlgCl p) 0 := by simpa using numer (p:=p) 2
  have h3 : VBound p (3 : PadicAlgCl p) 0 := by simpa using numer (p:=p) 3
  have h4 : VBound p (4 : PadicAlgCl p) 0 := by simpa using numer (p:=p) 4
  have h6 : VBound p (6 : PadicAlgCl p) 0 := by simpa using numer (p:=p) 6
  have h27 : VBound p (27 : PadicAlgCl p) 0 := by simpa using numer (p:=p) 27
  have hL : VBound p (L a) 0 := by
    exact (((ha.pow 2).mono (by simp)).sub ((h4.mul ha).mono (by simp))).add h6
  have hC : VBound p (C a) 0 :=
    ((ha.pow 3).mono (by simp)).sub ((h27.mul (vA_int ha)).mono (by simp))
  have hl : VBound p (L' a) 0 := ((h2.mul ha).mono (by simp)).sub h4
  have hc : VBound p (C' a) 0 := ((h3.mul (ha.pow 2)).mono (by simp)).sub
    ((h27.mul (h2.mul (ha.sub VExact.one.bound))).mono (by simp))
  have hz : VBound p (Z' a) 0 := by simpa [Z'] using (hL.mul hc).add (hC.mul hl)
  exact ((he.mul hz).mono (by simp)).sub (((hs.mul h6).mul (ha.pow 5)).mono (by simp))

end LargeProfile.Dyad
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.SquareRadius with distinct profile names.
Two different dyadic radii over an even square.
-/
noncomputable section
namespace LargeProfile.Dyad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

variable {p : ℕ} [Fact p.Prime] {Y a e S : PadicAlgCl p} {x y n : ℝ}

lemma at_half (he : e^2=M a) (hA : VExact p (A a) (3/2)) : VExact p e 0 := by
  have hh : VExact p (e^2) 0 := by
    rw [he,show M a=1+A a by unfold M A; ring]
    exact VExact.one.add_of_lt hA.bound (by norm_num)
  simpa using hh.of_pow (by decide)

lemma radius_sum (h2 : VExact p (2 : PadicAlgCl p) 1)
    (ha : VExact p a (1/2)) (hA : VExact p (A a) (3/2)) :
    VBound p (C a+27*L a) 2 := by
  have h56 : VBound p (56 : PadicAlgCl p) (3/2) := by
    have hh := (v4 h2).bound.mul (numer (p:=p) 14)
    norm_num at hh
    exact hh.mono (by norm_num)
  have h108 : VBound p (108 : PadicAlgCl p) 2 := by
    have hh := (v4 h2).bound.mul (numer (p:=p) 27)
    norm_num at hh
    exact hh
  have ht := hA.bound.add ((h2.mul ha).bound.mono (by norm_num))
  rw [show C a+27*L a=a*(A a+2*a-56)+108 by unfold C L A; ring]
  exact ((ha.bound.mul (ht.sub h56)).mono (by norm_num)).add h108

lemma radius (h2 : VExact p (2 : PadicAlgCl p) 1)
    (h3 : VExact p (3 : PadicAlgCl p) 0)
    (ha : VExact p a (1/2)) (hA : VExact p (A a) (3/2))
    (he : VExact p e 0) (hS : VExact p S ((x-n)/2)) (hs : e*Z a=S*a^6)
    (hx : 2 ≤ x) (hn : n=0) : VBound p (L a) 2 ∧ VBound p (C a) 2 := by
  have hh := hS.mul (ha.pow 6)
  rw [← hs] at hh
  have hz := he.cancel_left (hh.bound.mono (show 0+4 ≤ (x-n)/2+(6:ℕ)*(1/2) by
    norm_num; linarith))
  have hc := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hh.ne).2
  have hl := val hc.1
  have hr := radius_sum h2 ha hA
  have hl' : VBound p (L a) 2 := by
    rw [hl.bound_iff]
    by_contra! h
    have hh' := ((v27 h3).mul hl).neg.add_of_lt hr (by linarith)
    rw [show -(27*L a)+(C a+27*L a) = C a by ring] at hh'
    have hu := (hl.mul hh').bound_iff.mp hz
    linarith
  have hq := hr.sub (((v27 h3).bound.mul hl').mono (by norm_num))
  exact ⟨hl',by simpa using hq⟩

lemma C_split (h2 : VExact p (2 : PadicAlgCl p) 1) (ha : VBound p a 0) :
    VBound p (C a-(a-1)*a^2) 1 := by
  have h13 : VBound p (13 : PadicAlgCl p) 0 := by simpa using numer (p:=p) 13
  have h27 : VBound p (27 : PadicAlgCl p) 0 := by simpa using numer (p:=p) 27
  have hh : VBound p (13*a^2-27*a+27) 0 :=
    (((h13.mul (ha.pow 2)).mono (by simp)).sub ((h27.mul ha).mono (by simp))).add h27
  have hv := h2.neg.bound.mul hh
  rw [add_zero] at hv
  exact hv.congr (by unfold C A; ring)

lemma at_unit (h2 : VExact p (2 : PadicAlgCl p) 1)
    (ha : VExact p a 0) (hA : VExact p (A a) 0)
    (he : e^2=M a) (hS : VExact p S ((x-n)/2)) (hs : e*Z a=S*a^6)
    (hx : 2 ≤ x) (hn : n=0) :
    VBound p (a-1) (1/2) ∧ VBound p e (1/2) ∧ VBound p (Z a) (1/2) := by
  have hL : VExact p (L a) 0 := by
    rw [show L a=A a+(4-2*a) by unfold L A; ring]
    exact hA.add_of_lt ((v4 h2).bound.sub_min (h2.mul ha).bound) (by norm_num)
  have hC := C_split h2 ha.bound
  have hh := hS.mul (ha.pow 6)
  rw [← hs] at hh
  have hu : VBound p (a-1) (1/2) := by
    by_contra h
    have ht := val (show a-1 ≠ 0 by intro he'; rw [he'] at h; exact h VBound.zero)
    have hd : padVal (a-1)<1/2 := lt_of_not_ge (mt ht.bound_iff.mpr h)
    have hM : VExact p (e^2) (2*padVal (a-1)) := by
      rw [he,M_sq]
      have hq := ht.pow 2
      push_cast at hq
      exact hq.add_of_lt h2.bound (by linarith)
    have hc := (ht.mul (ha.pow 2)).add_of_lt hC (by push_cast; linarith)
    rw [add_sub_cancel] at hc
    have hq := ((hM.of_pow (by decide)).mul (hL.mul hc)).unique hh
    push_cast at hq
    linarith
  have hv := val (mul_ne_zero_iff.mp hh.ne).1
  have hb : VBound p (e^2) 1 := by
    rw [he,M_sq]
    exact ((hu.pow 2).mono (by norm_num)).add h2.bound
  have hz : VBound p (C a) (1/2) := by
    have hq := (hC.mono (show 1/2 ≤ (1:ℝ) by norm_num)).add ((hu.mul (ha.bound.pow 2)).mono (by norm_num))
    simpa using hq
  exact ⟨hu,hv.bound_iff.mpr (by have hq := (hv.pow 2).bound_iff.mp hb
                                 push_cast at hq
                                 linarith),by simpa [Z] using hL.bound.mul hz⟩
end LargeProfile.Dyad
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.DyadSquare with distinct profile names.
The contribution at two above the square. The difference of the two
radii gives an exact count of the more expensive directions.
-/
noncomputable section
namespace LargeProfile.Dyad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
variable {p : Nat.Primes} {Y a e i : PadicAlgCl p.val} {x y n : ℝ}

lemma square_half (u : Entry Y x y n) (v : Point Y a e) (hi : i^2 = -1)
    (hp : p.val = 2) (h2 : VExact p.val (2 : PadicAlgCl p.val) 1)
    (h3 : VExact p.val (3 : PadicAlgCl p.val) 0)
    (ha : VExact p.val a (1/2)) (hA : VExact p.val (A a) (3/2))
    (hB : VExact p.val (B a) (3/2)) (hx : 2 ≤ x) (hn : n=0) :
    Net p (mark i a e) (-(1/14)) := by
  obtain ⟨S,hS,hs⟩ := viaSquare u v h2 hx hn
  have he := at_half v.aux hA
  obtain ⟨hL,hC⟩ := radius h2 h3 ha hA he hS.val hs hx hn
  have hZ : VBound p.val (Z a) 4 := (hL.mul hC).mono (by norm_num)
  have hu := ha.bound.mono (show (0:ℝ) ≤ 1/2 by norm_num)
  have h₁ := fun j => de j hu he.bound h2 v.aux
  have h₂ := fun j => ds j ha he.bound (hZ.mono (show (2:ℝ) ≤ 4 by norm_num))
    (Z_error j hu hL hC (by norm_num)) hS hs (by norm_num)
  have hj := solve_a h2 ha hB he.bound v.aux hs hZ h₁ h₂ (m:=-3/2) (by norm_num)
  have ht := derivative_A h2 hj (by norm_num) hA (by norm_num)
  exact (half_score (p:=p) hi v.aux hp h2 (by norm_num) (by norm_num) ht).mono (by norm_num)

lemma square_unit (u : Entry Y x y n) (v : Point Y a e) (hi : i^2 = -1)
    (hp : p.val = 2) (h2 : VExact p.val (2 : PadicAlgCl p.val) 1)
    (ha : VExact p.val a 0) (hA : VExact p.val (A a) 0)
    (hB : VExact p.val (B a) 0) (hx : 2 ≤ x) (hn : n=0) :
    Net p (mark i a e) (-(2/7)) := by
  obtain ⟨S,hS,hs⟩ := viaSquare u v h2 hx hn
  obtain ⟨hu,he,hZ⟩ := at_unit h2 ha hA v.aux hS.val hs hx hn
  have h₁ := fun j => de j ha.bound (he.mono (by norm_num)) h2 v.aux
  have h₂ := fun j => ds j ha (he.mono (by norm_num)) (hZ.mono (by norm_num : (-1:ℝ) ≤ 1/2))
    ((Z_error j ha.bound (L_proxy j ha.bound).val (C_proxy j ha.bound).val le_rfl).mono (by norm_num)) hS hs (by norm_num)
  have hj := solve_a h2 ha hB he v.aux hs hZ h₁ h₂ (m:=-3/2) (by norm_num)
  have hF := F_bound ha.bound he (hS.val.bound.mono (show 1/2 ≤ (x-n)/2 by linarith))
  have hj' := solve_e h2 ha hB he v.aux hs hu hF h₁ h₂
  have hU : JBound (a-1) (1/2) (-3/2) := by
    exact (hj.bound.sub (JExact.one.bound.mono le_rfl (by norm_num))).tighten hu
  have hV : JBound ((a-1)*e) 0 (-1) := (hU.mul hj').mono (by norm_num) (by norm_num)
  have hA' := (derivative_A h2 hj le_rfl hA (by norm_num)).bound.mono le_rfl
    (show -1 ≤ (-3:ℝ)/2+1 by norm_num)
  have ht : JBound (mark i a e) 0 (-1) := by
    simpa [mark] using (i_jet hi h2).bound.mul (hA'.sub hV)
  have hv := unit_mark (mark_ne hi v.aux) ((h2.mul (i_unit hi)).mul hA)
    (mark_relation hi v.aux) (by norm_num)
  exact ((joint_gain hp (Chart.direct (p:=p) ht) le_rfl
    (by norm_num) (by norm_num)).net hv).mono (by norm_num)

end LargeProfile.Dyad
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.DyadTotal with distinct profile names.
The local inequality at two, obtained by summing over the fibre.
-/
noncomputable section
namespace LargeProfile.Dyad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Finset

variable {p : Nat.Primes} {Y i : PadicAlgCl p.val} {x y n : ℝ}
    (u : Entry Y x y n) (hi : i^2 = -1) (hp : p.val = 2)
    (h2 : VExact p.val (2 : PadicAlgCl p.val) 1) (h3 : VExact p.val (3 : PadicAlgCl p.val) 0)
include u hi hp h2 h3

section
variable {a e : PadicAlgCl p.val} (v : Point Y a e)
include v

lemma high (hn : 0 < n) : Net p (mark i a e) (pole n) := by
  have ha := val v.nz
  have hA := val (v.ne u.cube.val.ne).1
  have hB := val (v.ne u.cube.val.ne).2
  rcases lt_trichotomy (padVal a) (1/2) with h|h|h
  · linarith [(below u v h2 h3 ha hA hB h).2.1]
  · rw [h] at ha
    linarith [(middle u v h2 h3 ha hA hB).1]
  obtain ⟨hk,hb,_,hh⟩ := above u v h2 h3 ha hA hB h
  rw [hk] at hA
  rw [hb] at hB
  exact at_pole u v hi hp h2 h3 ha hA hB hn hh

lemma cube (hy : 0 < y) : Net p (mark i a e) (score (padVal a) (padVal (A a))) := by
  have ha := val v.nz
  have hA := val (v.ne u.cube.val.ne).1
  have hB := val (v.ne u.cube.val.ne).2
  rcases lt_trichotomy (padVal a) (1/2) with h|h|h
  · obtain ⟨hk,_,hh⟩ := below u v h2 h3 ha hA hB h
    rw [hk] at hA ⊢
    rcases hh with g|g
    · linarith [g.2.1]
    exact at_low u v hi hp h2 ha hA g.2
  · rw [h] at ha ⊢
    rcases (middle u v h2 h3 ha hA hB).2 with g|g
    · linarith [g.2.2]
    exact at_mid u v hi hp h2 ha hA g.2
  linarith [(above u v h2 h3 ha hA hB h).2.2.1,(u.at_y hy).2]

lemma square (hx : 2 ≤ x) : Net p (mark i a e) ((3*padVal a-2)/7) := by
  obtain ⟨hy,hn⟩ := u.at_x (by linarith)
  have ha := val v.nz
  have hA := val (v.ne u.cube.val.ne).1
  have hB := val (v.ne u.cube.val.ne).2
  rcases lt_trichotomy (padVal a) (1/2) with h|h|h
  · obtain ⟨hk,_,hh⟩ := below u v h2 h3 ha hA hB h
    rcases hh with ⟨ha',_,hb⟩|g
    · rw [ha'] at ha ⊢
      rw [show padVal (A a)=0 by linarith] at hA
      rw [hb] at hB
      exact (square_unit (p:=p) u v hi hp h2 ha hA hB hx hn).mono (by norm_num)
    linarith [g.1]
  · rw [h] at ha ⊢
    rcases (middle u v h2 h3 ha hA hB).2 with ⟨hk,hb,_⟩|g
    · rw [hk] at hA
      rw [hb] at hB
      exact (square_half (p:=p) u v hi hp h2 h3 ha hA hB hx hn).mono (by norm_num)
    linarith [g.1]
  linarith [(above u v h2 h3 ha hA hB h).2.2.1]
end

lemma total {a e : Index → PadicAlgCl p.val} (f : Family Y a e)
    (he : 2 ≤ x ∨ 0 < y ∨ 0 < n) :
    Earnings p (fun j => mark i (a j) (e j))
      (0.09266*y - 12/7 - (if n=11 then 3/7 else 0)) := by
  rcases he with hx|hy|hn
  · obtain ⟨hy,hn⟩ := u.at_x (by linarith)
    refine ⟨fun j => (3*padVal (a j)-2)/7,fun j => square u hi hp h2 h3 (f.pt j) hx,?_⟩
    rw [← sum_div,sum_sub_distrib,← mul_sum,prod_constant u f h2 h3]
    norm_num [Index,hy,hn]
  · refine ⟨fun j => score (padVal (a j)) (padVal (A (a j))),
      fun j => cube u hi hp h2 h3 (f.pt j) hy,?_⟩
    simp only [score,sum_sub_distrib,← mul_sum,prod_A u f h2,neg_product u f hy h2 h3 (.inl rfl)]
    norm_num [Index,(u.at_y hy).2]
    linarith
  refine ⟨fun _ => pole n,fun j => high u hi hp h2 h3 (f.pt j) hn,?_⟩
  norm_num [Index,(u.at_n hn).2,pole]
  split <;> norm_num

end LargeProfile.Dyad
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.Global with distinct profile names.
Global inequality for a square and cube separated by an integer with
all prime valuations large. The term for variation at ordinary primes
disappears once the minimum positive valuation exceeds eleven.
-/
noncomputable section
namespace LargeProfile
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OrderTriple Real

def charge (k : ℕ) : ℝ := if k=11 then 3/77 else 0

def target (t u k : ℕ) (p : Nat.Primes) :=
  0.09266*u.factorization p.val - 12/7*(if p.val=2 then 1 else 0) -
    27/7*(if p.val=3 then 1 else 0) - charge k*t.factorization p.val

lemma sum_target (t u k : ℕ) : HasPrimeSum (target t u k)
    (0.09266*log u - 12/7*log 2 - 27/7*log 3 - charge k*log t) :=
  ((((HasPrimeSum.factorization u).const_mul 0.09266).sub
    (HasPrimeSum.two.const_mul (12/7))).sub (HasPrimeSum.three.const_mul (27/7))).sub
    ((HasPrimeSum.factorization t).const_mul (charge k))

variable {t y v k : ℕ} {X Y : ℤ}

lemma danger (p : Nat.Primes) (ft : Full k t) (hk : 11 ≤ k) :
    (if (t.factorization p.val:ℝ)=11 then 3/7 else 0) ≤ charge k*t.factorization p.val := by
  by_cases hd : p.val ∣ t
  · have h := ft p.val p.prop hd
    have he : (k:ℝ) ≤ t.factorization p.val := by exact_mod_cast h
    have hk' : (11:ℝ) ≤ k := by exact_mod_cast hk
    unfold charge
    split <;> split <;> try linarith
    have hv : t.factorization p.val = 11 := by exact_mod_cast (by assumption :
      (t.factorization p.val:ℝ)=11)
    omega
  norm_num [vanishes hd]

lemma earnings {p : Nat.Primes} {i : PadicAlgCl p.val} {a e : Index → PadicAlgCl p.val}
    (g : Signed t (y^3) v X Y) (fv : Full 2 v) (ft : Full k t) (hk : 11 ≤ k)
    (hi : i^2 = -1) (f : Family (parameter (PadicAlgCl p.val) X Y) a e) :
    Earnings p (fun j => mark i (a j) (e j)) (target t (y^3) k p) := by
  have u := arithmetic (p:=p.val) g fv (ft.mono hk)
  have hd := danger p ft hk
  have h₂ := VExact.two (p:=p.val)
  have h₃ := threes (p:=p.val)
  unfold target
  by_cases h : p.val=2
  · have h' : p.val ≠ 3 := by omega
    rw [ite_eq_left h] at h₂ ⊢
    rw [ite_eq_right h'] at h₃ ⊢
    obtain ⟨d,hd',hl⟩ := Dyad.total (p:=p) u hi h h₂ h₃ f (even_term g fv h)
    exact ⟨d,hd',by linarith⟩
  rw [ite_eq_right h] at h₂ ⊢
  obtain ⟨d,hd',hl⟩ := Odd.total (p:=p) u f hi h₂ h₃ (by split <;> simp)
  exact ⟨d,hd',by linarith⟩

lemma parameter_far (g : Signed t (y^3) v X Y) (hf : 3000000000000000*t ≤ y^3) :
    far (parameter ℂ X Y) := by
  have hv : ‖(Y:ℂ)‖ = ((y^3:ℕ):ℝ) := by
    simpa using g.norm_right (y:=Y) (n:=1) (by simp)
  have ht := g.sum.a_pos
  rw [far,parameter,norm_div,norm_neg,hv,← Int.cast_sub,g.diff,Int.cast_natCast,
    Complex.norm_natCast,le_div_iff₀ (by exact_mod_cast ht : 0 < (t:ℝ))]
  exact_mod_cast hf

theorem global_inequality (g : PrimitiveSum t (y^3) v) (fv : Full 2 v) (ft : Full k t)
    (hk : 11 ≤ k) (hf : 3000000000000000*t ≤ y^3) :
    0.09266*log ((y^3:ℕ):ℝ) ≤ 8.879 + charge k*log t := by
  obtain ⟨X,Y,h⟩ := signed g
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1:Qbar) (by decide : 0<2)
  have hn : parameter Qbar X Y ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr h.right_ne))
      (sub_ne_zero.mpr (Int.cast_injective.ne h.ne))
  obtain ⟨a,e,f⟩ := family _ hn hi
  have hs := sum_target t (y^3) k
  have hh := compare_family hi f (g:=target t (y^3) k)
    (by intro σ; simpa only [parameter,map_div₀,map_neg,map_sub,map_intCast] using parameter_far h hf)
    hs.fin (by
      intro p σ
      have hm := f.map σ
      simp only [parameter,map_div₀,map_neg,map_sub,map_intCast] at hm
      exact earnings h fv ft hk (by rw [← map_pow,hi,map_neg,map_one]) hm)
  rw [hs.eq] at hh
  linarith only [hh,log_two_lt_d9,log_three_lt_d9]

end LargeProfile
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.Cap with distinct profile names.
A uniform finite cutoff in the imbalanced region.
-/
noncomputable section
namespace LargeProfile
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OrderTriple Real

variable {t y v M k : ℕ}

theorem far_cap (g : PrimitiveSum t (y^3) v) (fv : Full 2 v) (ft : Full k t)
    (hk : 11 ≤ k) (hf : 3000000000000000*t ≤ y^3) : y^3 < 2^202 := by
  by_contra! hy
  have h := global_inequality g fv ft hk hf
  have ht : 0 < (t:ℝ) := by exact_mod_cast g.a_pos
  have h₁ : (2:ℝ)^202 ≤ ↑(y^3:ℕ) := by exact_mod_cast hy
  have ht' : 2^51*t ≤ y^3 :=
    le_trans (Nat.mul_le_mul_right t (by decide +kernel : 2^51 ≤ 3000000000000000)) hf
  have h₂ : (2:ℝ)^51*t ≤ ↑(y^3:ℕ) := by exact_mod_cast ht'
  have ha := log_le_log (by positivity) h₁
  have hb := log_le_log (by positivity) h₂
  rw [log_pow,Nat.cast_ofNat] at ha
  rw [log_mul (by positivity) ht.ne',log_pow,Nat.cast_ofNat] at hb
  unfold charge at h
  split at h <;> linarith only [ha,hb,h,log_two_gt_d9]

lemma relative (hm : 2^202 ≤ M) (hs : 16*t^4 < M^3) :
    3000000000000001*t < M := by
  by_contra! h
  have hn : 0 < M := by omega
  have h₁ := Nat.pow_le_pow_left h 4
  rw [mul_pow] at h₁
  have h₂ : 3000000000000001^4 ≤ 16*M :=
    le_trans (by decide +kernel : 3000000000000001^4 ≤ 16*2^202) (Nat.mul_le_mul_left _ hm)
  have h₃ := calc
    M^4 ≤ (16*M)*t^4 := le_trans h₁ (Nat.mul_le_mul_right _ h₂)
    _ = M*(16*t^4) := by ring
    _ < M*M^3 := Nat.mul_lt_mul_of_pos_left hs hn
    _ = M^4 := by ring
  exact (lt_irrefl _ h₃)

theorem balanced_cap (g : PrimitiveSum t (y^3) v) (fv : Full 2 v) (ft : Full k t)
    (hk : 11 ≤ k) (hM : y^3 ≤ M) (hm : M ≤ y^3+t) (hs : 16*t^4 < M^3) :
    y^3 < 2^202 ∧ M < 2^203 ∧ t < 2^152 := by
  have hy : y^3 < 2^202 := by
    by_contra! he
    have ht := relative (he.trans hM) hs
    exact (not_lt_of_ge he) (far_cap g fv ft hk (by omega))
  have h₀ : M < 2^203 := by
    by_contra! he
    have ht := relative (show 2^202 ≤ M by omega) hs
    omega
  refine ⟨hy,h₀,?_⟩
  by_contra! ht
  have hv := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left ht 4)
  have hu := Nat.pow_le_pow_left h₀.le 3
  have h₁ : 16*(2^152)^4 < (2^203)^3 := hv.trans_lt (hs.trans_le hu)
  exact (by decide +kernel : ¬16*(2^152)^4 < (2^203)^3) h₁

end LargeProfile
end
