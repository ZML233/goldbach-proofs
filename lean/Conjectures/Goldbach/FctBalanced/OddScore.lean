import Conjectures.Goldbach.FctBalanced.OddCases
import Conjectures.Goldbach.FctBalanced.RatioPull
import Conjectures.Goldbach.FctBalanced.MarkJet

/-
SPDX-License-Identifier: Apache-2.0
The contribution of the integral and exterior coordinates at odd primes.
-/
noncomputable section
namespace SquareProfile.Odd
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Real

def score (h k n : ℝ) :=
  0.18061*k - 0.09266*min 0 h - 3/7*(h-min 0 h) + 3/7*(n/12-(if n=11 then 1/12 else 0))

variable {p : Nat.Primes} {Y a e i r : PadicAlgCl p.val} {x y n h k b z d : ℝ}

lemma exterior (u : Entry Y x y n) (v : Point Y a e) (hi : i^2 = -1)
    (h2 : VExact p.val (2 : PadicAlgCl p.val) 0)
    (h3 : VExact p.val (3 : PadicAlgCl p.val) z) (hz : 0 ≤ z)
    (ha : VExact p.val a h) (hh : h < 0) (hA : VExact p.val (A a) k) :
    Net p (mark i a e) (score h k n) := by
  have hA' := vA_small h2 le_rfl ha (by linarith)
  have hk := hA.unique hA'
  have hB := vB_left h2 h3 ha hA' (by linarith)
  have he := equation u v ha hA' hB
  have hy : 0 < y := by linarith [u.n0]
  have hn := (u.at_y hy).2
  have hw := vW h2 ha hA'
  have hj := jet_quartic h2 u.ratY hw (vW27 hA' hB) (v.quartic hA'.ne) (by linarith)
    (l:=2*0+3*h-2*h-1) (by linarith) (by rw [le_min_iff]; constructor <;> linarith)
  have hj' : JExact (A a) (2*h) (2*h-1) := by
    simpa using pull_small h2 le_rfl ha hh hA' hj zero_le_one le_rfl
  have hc : JExact (2*i*A a) (-(-2*h)) (-(-2*h)-1) :=
    exactJet (j_coefficient h2 hi hj' le_rfl) rfl (by ring) (by ring)
  obtain ⟨hh',hv⟩ := short_chart (p:=p) (mark_ne hi v.aux) hc
    (mark_relation hi v.aux) (by linarith) zero_le_one
  have ht := hh'.short (by linarith) (by linarith [u.y3 hy])
  rw [Net,hv,score,min_eq_right hh.le,hn,ite_eq_right (by norm_num : (0:ℝ) ≠ 11)]
  exact ht.mono (by linarith)

lemma from_lane (v : Lane Y a e r) (hi : i^2 = -1)
    (h2 : VExact p.val (2 : PadicAlgCl p.val) 0) (hs : VExact p.val (r-1) 0)
    (hj : JBound r 0 d) (hd : d ≤ 0) : Net p (mark i a e) (3/7*d) := by
  have h := Chart.direct (p:=p) (v.jet_mark hi h2 hj hd)
  exact (h.loss le_rfl hd).net (v.unit_mark hi h2 hs)

lemma long_lane (v : Lane Y a e r) (hi : i^2 = -1)
    (h2 : VExact p.val (2 : PadicAlgCl p.val) 0) (hs : VExact p.val (r-1) 0)
    (hj : JBound r 0 0) (hA : JExact (A a) k (k-1)) (hk : 3 ≤ k) :
    Net p (mark i a e) (k*0.18061) := by
  have hv := v.unit_mark hi h2 hs
  have h₁ := integral_unit (v.jet_mark hi h2 hj le_rfl) hv
  have h₂ := (j_coefficient h2 hi hA le_rfl).mul_loss h₁
  rw [← mark_relation hi v.aux,zero_add,add_zero] at h₂
  have hh : Chart (p:=p) (mark i a e) (log 2/2) (k-0) (k-0-1) := by
    rcases h₂.peel_sq_one h2 (by linarith) (by linarith) with h|h
    · exact Chart.right h.1.bound
    exact Chart.left h.1.bound
  rw [sub_zero] at hh
  exact (hh.long (by linarith) (by linarith)).net hv

lemma centre (u : Entry Y x y n) (v : Lane Y a e r) (hi : i^2 = -1)
    (h2 : VExact p.val (2 : PadicAlgCl p.val) 0)
    (h3 : VExact p.val (3 : PadicAlgCl p.val) z) (hz : 0 ≤ z)
    (ha : VExact p.val a 0) (hA : VExact p.val (A a) k) :
    Net p (mark i a e) (score 0 k n) := by
  have hB := val (v.toPoint.ne u.cube.val.ne).2
  have he := equation u v.toPoint ha hA hB
  have hk := hA.bound_iff.mp (vA_int ha.bound)
  have hb := hB.bound_iff.mp (vB_int ha.bound)
  have hn : n=0 := by
    rcases u.n0.eq_or_lt with h|h
    · exact h.symm
    linarith [(u.at_n h).2]
  have hs := v.s_unit h2 ha.bound
  have hr : VBound p.val r 0 := by simpa using hs.bound.add VExact.one.bound
  have hD := v.vD h2 hs ha
  have hQ := v.vQ hs h2 hB
  have hj := off_zero u v h2 h3 hz hr hD hQ hn hb (by linarith)
  have hp : score 0 k n = k*0.18061 := by rw [hn,score]; norm_num; ring
  rw [hp]
  rcases hk.eq_or_lt with h|h
  · exact (from_lane (p:=p) v hi h2 hs hj le_rfl).mono (by linarith)
  have hq := v.vQ hs h2 (vB_left h2 h3 ha hA (by linarith))
  have hh := hQ.unique hq
  norm_num at hq
  have he' : k=y-n := by linarith
  rw [he']
  exact long_lane v hi h2 hs hj (v.jet_A h2 hs hj hq hD u)
    (by linarith [u.y3 (by linarith)])

end SquareProfile.Odd
end
