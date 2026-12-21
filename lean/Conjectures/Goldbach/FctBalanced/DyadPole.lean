import Conjectures.Goldbach.FctBalanced.DyadCube

/-
SPDX-License-Identifier: Apache-2.0
Even high powers. An extra quarter in the derivative loss is only
needed at the first possible positive valuation.
-/
noncomputable section
namespace SquareProfile.Dyad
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

end SquareProfile.Dyad
end
