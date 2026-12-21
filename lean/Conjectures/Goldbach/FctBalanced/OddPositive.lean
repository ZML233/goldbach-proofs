import Conjectures.Goldbach.FctBalanced.OddScore

/-
SPDX-License-Identifier: Apache-2.0
Classification of roots reducing to zero. In residue characteristic
three the intermediate radius has a separate contribution.
-/
noncomputable section
namespace SquareProfile.Odd
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
variable {p : Nat.Primes} {Y a e i r : PadicAlgCl p.val} {x y n h k b z : ℝ}

lemma classify (u : Entry Y x y n) (v : Point Y a e)
    (h2 : VExact p.val (2 : PadicAlgCl p.val) 0)
    (h3 : VExact p.val (3 : PadicAlgCl p.val) z) (hz : z = 0 ∨ z = 1)
    (ha : VExact p.val a h) (hh : 0 < h)
    (hB : VExact p.val (B a) b) :
    (z=1 ∧ h=1 ∧ n=0 ∧ 3*b=y+12) ∨ (0<n ∧ 12*h=n+9*z ∧ b=3*z) := by
  have hA := vA_large h2 ha (by linarith) hh
  have he := equation u v ha hA hB
  rcases lt_trichotomy h z with h'|h'|h'
  · have hb := hB.unique (vB_left h2 h3 ha hA (by linarith))
    have hn : 0 < n := by linarith [u.y0]
    have hz' : z≤1 := by rcases hz with g|g <;> linarith
    linarith [u.high hn,(u.at_n hn).2]
  · have he' : z=1 := hz.resolve_left (by linarith)
    have hb := vB_lower h2 h3 ha hA hB
    rw [min_eq_right (by linarith)] at hb
    have hn : n=0 := by
      rcases u.n0.eq_or_lt with h|h
      · exact h.symm
      linarith [u.high h,(u.at_n h).2]
    exact .inl ⟨he',by linarith,hn,by linarith⟩
  have hb := hB.unique (vB_right h2 h3 ha hA (by linarith))
  have hn : 0 < n := by linarith [u.y0]
  exact .inr ⟨hn,by linarith [(u.at_n hn).2],by linarith⟩

lemma positive (u : Entry Y x y n) (v : Lane Y a e r) (hi : i^2 = -1)
    (h2 : VExact p.val (2 : PadicAlgCl p.val) 0)
    (h3 : VExact p.val (3 : PadicAlgCl p.val) z) (hz : z = 0 ∨ z = 1)
    (ha : VExact p.val a h) (hh : 0 < h) (hA : VExact p.val (A a) k) :
    Net p (mark i a e) (score h k n) := by
  have hk := hA.unique (vA_large h2 ha (by linarith) hh)
  have hs := v.s_unit h2 (ha.bound.mono hh.le)
  have hr : VBound p.val r 0 := by simpa using hs.bound.add VExact.one.bound
  have hD := v.vD h2 hs ha
  have hb := val (v.toPoint.ne u.cube.val.ne).2
  have hQ := v.vQ hs h2 hb
  rw [score,min_eq_left hh.le,hk]
  rcases classify (p:=p) u v.toPoint h2 h3 hz ha hh hb with
    ⟨rfl,rfl,rfl,hb'⟩|⟨hn,he,hb'⟩
  · have hj := at_three u v h2 h3 hr hD hQ rfl hb'
    exact (from_lane (p:=p) v hi h2 hs hj (by norm_num)).mono (by norm_num)
  have hj := at_pole u v h2 h3 hz hr hD hQ hn he hb'
  have hl : loss n z ≤ 0 := by unfold loss; rcases hz with h|h <;> split <;> linarith
  exact (from_lane (p:=p) v hi h2 hs hj hl).mono (by unfold loss; linarith)

lemma at_point (u : Entry Y x y n) (v : Point Y a e) (hi : i^2 = -1)
    (h2 : VExact p.val (2 : PadicAlgCl p.val) 0)
    (h3 : VExact p.val (3 : PadicAlgCl p.val) z) (hz : z = 0 ∨ z = 1) :
    Net p (mark i a e) (score (padVal a) (padVal (A a)) n) := by
  have ha := val v.nz
  have hA := val (v.ne u.cube.val.ne).1
  have hz' : 0 ≤ z := by rcases hz with h|h <;> linarith
  rcases lt_trichotomy (padVal a) 0 with h|h|h
  · exact exterior u v hi h2 h3 hz' ha h hA
  · rw [h] at ha ⊢
    exact centre u (lane v) hi h2 h3 hz' ha hA
  exact positive u (lane v) hi h2 h3 hz ha h hA

end SquareProfile.Odd
end
