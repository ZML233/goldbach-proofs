import Conjectures.Goldbach.FctBalanced.DyadDepth
import Conjectures.Goldbach.FctBalanced.DyadRates

/-
SPDX-License-Identifier: Apache-2.0
The two sets of roots above an even cube. The intermediate coordinate
has a noncritical derivative over the whole range used here.
-/
noncomputable section
namespace SquareProfile.Dyad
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

end SquareProfile.Dyad
end
