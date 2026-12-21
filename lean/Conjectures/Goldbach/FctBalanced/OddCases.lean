import Conjectures.Goldbach.FctBalanced.OddLane
import Conjectures.Goldbach.FctBalanced.OddRadius

/-
SPDX-License-Identifier: Apache-2.0
The common jet estimate on each of the integral branches at an odd prime.
-/
noncomputable section
namespace SquareProfile.Odd
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

variable {p : ℕ} [Fact p.Prime] {Y a e i r : PadicAlgCl p}
    {x y n h k b z g : ℝ}

lemma viaY (u : Entry Y x y n) (v : Lane Y a e r)
    (h2 : VExact p (2 : PadicAlgCl p) 0) :
    JExact (Y/16) (y-n) (y-n-1) ∧ R r*Q r^3 = Y/16*D r^12 := by
  have h16 : JBound (16:PadicAlgCl p) 0 0 := by simpa using JBound.natCast (p:=p) 16
  exact ⟨by simpa using u.ratY.div_loss (integral_unit h16 (sixteen h2)),v.ratioY⟩

lemma off_zero (u : Entry Y x y n) (v : Lane Y a e r)
    (h2 : VExact p (2 : PadicAlgCl p) 0)
    (h3 : VExact p (3 : PadicAlgCl p) z) (hz : 0 ≤ z)
    (hr : VBound p r 0) (hD : VExact p (D r) 0) (hQ : VExact p (Q r) b)
    (hn : n = 0) (hb : 0 ≤ b) (he : 3*b ≤ y) : JBound r 0 0 := by
  rcases hb.eq_or_lt with h|h
  · exact x_derivative h2 h3 hz hr le_rfl (by linarith) hD hQ
      (u.integral_root (v.root hD) h2 hn)
      (div_mul_cancel₀ _ (pow_ne_zero 6 hD.ne)).symm
      (l:=0) (by norm_num) (by norm_num) (by linarith [u.x0]) (by linarith)
  have hy : 0 < y := by linarith
  have hP : VExact p (P r) 0 := by simpa [(u.at_y hy).1,hn] using v.vP u hD
  obtain ⟨hw,hy'⟩ := viaY u v h2
  exact y_derivative h2 h3 hz hr le_rfl (by linarith) hD hQ hP hw hy'
    (l:=0) hb (by linarith) (by linarith [u.y3 hy]) (by linarith) (by linarith)

lemma at_three (u : Entry Y x y n) (v : Lane Y a e r)
    (h2 : VExact p (2 : PadicAlgCl p) 0) (h3 : VExact p (3 : PadicAlgCl p) 1)
    (hr : VBound p r 0) (hD : VExact p (D r) 1) (hQ : VExact p (Q r) b)
    (hn : n = 0) (he : 3*b = y+12) : JBound r 0 (-1) := by
  have hr' := radius_full h2 h3 hr hD.bound (hQ.bound.mono (by linarith [u.y0]))
  rcases u.y0.eq_or_lt with h|h
  · exact x_derivative h2 h3 zero_le_one hr' (by norm_num) (by norm_num) hD hQ
      (u.integral_root (v.root hD) h2 hn)
      (div_mul_cancel₀ _ (pow_ne_zero 6 hD.ne)).symm
      (l:=6) (by norm_num) (by norm_num) (by linarith [u.x0]) (by linarith)
  obtain ⟨hw,hy'⟩ := viaY u v h2
  exact y_derivative h2 h3 zero_le_one hr' (by norm_num) (by norm_num) hD hQ
    (v.vP u hD) hw hy' (l:=4) (by linarith) (by norm_num)
    (by linarith [u.y3 h]) (by linarith) (by linarith [(u.at_y h).1])

def loss (n z : ℝ) : ℝ := -(3/4)*z - (if n=11 then 1/12 else 0)

lemma at_pole (u : Entry Y x y n) (v : Lane Y a e r)
    (h2 : VExact p (2 : PadicAlgCl p) 0)
    (h3 : VExact p (3 : PadicAlgCl p) z) (hz : z = 0 ∨ z = 1)
    (hr : VBound p r 0) (hD : VExact p (D r) h) (hQ : VExact p (Q r) b)
    (hn : 0 < n) (hh : 12*h = n+9*z) (hb : b = 3*z) :
    JBound r 0 (loss n z) := by
  have hz₀ : 0 ≤ z := by rcases hz with h|h <;> linarith
  have hn' := u.high hn
  have hx := (u.at_n hn).1
  have hr' : VBound p r (z/2) := by
    rcases hz with hz|hz
    · simpa [hz] using hr
    rw [hz] at h3 ⊢
    exact radius_half h2 h3 hr (hD.bound.mono (by linarith))
  have hs := u.square_root (v.root hD) h2
    (f:=(x-n)/2-1) (by unfold toll; split <;> linarith)
  refine x_derivative h2 h3 hz₀ hr' (by linarith) (by linarith) hD hQ hs
    (div_mul_cancel₀ _ (pow_ne_zero 6 hD.ne)).symm
    (l:=2*b+loss n z-h) ?_ ?_ ?_ (by linarith)
  · unfold loss
    split <;> linarith
  · unfold loss
    rcases u.sn with h|h|h <;> split <;> first | contradiction | linarith
  unfold loss
  split <;> linarith

end SquareProfile.Odd
end
