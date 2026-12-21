import Conjectures.Goldbach.FcxSquareSmall.Charts
import Conjectures.Goldbach.FcxSquareSmall.Prices

/-
SPDX-License-Identifier: Apache-2.0
Local bounds for a signed cube, a square and an eleven-full term.
Adapted for the interval [1,2) from the OpenAI NumberTheory
constructions in Conjectures.Erdos.Oai14OrderTriple under Apache-2.0.
Source modules include FourthRoots.
-/

noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape

variable {p : ℕ} [Fact p.Prime] {w x y z r : PadicAlgCl p} {m : ℕ}

lemma prime_near (hw : hex.Root w) (hm : 11 ≤ m)
    (hr : JExact (r^2) m ((m:ℝ)-1))
    (hz : z^3 - ε true = ε true * (2*r/(1-r))) :
    NetIso .first w z (earnIso m + bonusIso p) := by
  have h₀ : (11:ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < (m:ℝ)/2 := by linarith
  have ht := hr.of_pow (show VExact p ((2:ℕ):PadicAlgCl p)
    (if p = 2 then 1 else 0) by simpa using (VExact.two (p:=p)))
  rw [Nat.cast_ofNat] at ht
  by_cases hp : p = 2
  · rw [ite_eq_left hp,show (m:ℝ)/2-1-1 = m/2-2 by ring] at ht
    have hv : VExact p (2:PadicAlgCl p) 1 := by simpa [hp] using (VExact.two (p:=p))
    apply net_active_twoIso (by omega) hw (cube_diff (by norm_num) hpos ht hv hz) (by linarith)
    rw [hp]
    exact even_offer h₀
  rw [ite_eq_right hp,sub_zero] at ht
  have h := cube_diff (by norm_num) hpos ht (two_unit hp) hz
  rw [zero_add] at h
  by_cases he : p = 3
  · apply (active3Iso he hw (by linarith) (by intro; linarith) h (k:=.first) (three_offer h₀)).mono
    rw [he]
    norm_num [extra]
  rw [bonusIso,ite_eq_right hp,ite_eq_right he,add_zero]
  exact active_largeIso he hw hpos h (plain_offer p h₀)

/-- At a divisor of the square, the depth of the negative branch is at least
one. The extra factor two in the difference pays for the derivative at two. -/
lemma square_near (hw : hex.Root w) (hm : 2 ≤ m)
    (hr : JExact (r^2) m ((m:ℝ)-1))
    (hz : z^3 - ε false = ε false * (2*r/(1-r))) :
    NetIso .first w z (awayDIso p) := by
  have h₀ : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < (m:ℝ)/2 := by linarith
  have ht := hr.of_pow (show VExact p ((2:ℕ):PadicAlgCl p)
    (if p = 2 then 1 else 0) by simpa using (VExact.two (p:=p)))
  rw [Nat.cast_ofNat] at ht
  have hd : JBound (z^3 - ε false) 1 0 := by
    by_cases hp : p = 2
    · rw [ite_eq_left hp,show (m:ℝ)/2-1-1 = m/2-2 by ring] at ht
      have hv : VExact p (2:PadicAlgCl p) 1 := by simpa [hp] using (VExact.two (p:=p))
      exact (cube_diff (by norm_num) hpos ht hv hz).mono (by linarith) (by linarith)
    rw [ite_eq_right hp, sub_zero] at ht
    exact (cube_diff (by norm_num) hpos ht (two_unit hp) hz).mono (by linarith) (by linarith)
  have h₁ : JExact (z^3) 0 0 := by
    simpa only [add_sub_cancel,min_self] using
      (exact_eps p false).add_of_lt hd (by norm_num)
  by_cases hp : p = 3
  · rw [awayDIso,ite_eq_left hp]
    refine net_at_threeIso _ hp hw h₁ le_rfl ?_
    have hv := (two_unit (show p ≠ 2 by omega)).neg.add_of_lt hd.val (by norm_num)
    convert hv using 1
    simp [ε]
    ring
  rw [awayDIso,ite_eq_right hp]
  exact net_unitIso _ hp hw h₁

def nearGain (j : Bool) (p m : ℕ) :=
  if j then earnIso m + bonusIso p else awayDIso p

lemma local_prime_near (hw : hex.Root w) (j : Bool) (hm : (if j then 11 else 2) ≤ m)
    (hx : JExact (x^2) 0 0) (hy : JExact (y^2) m ((m:ℝ)-1)) :
    LocalIso .first w (ε j*(x+y)) (x-y) (nearGain j p m) := by
  have hv : VExact p x 0 := by simpa using hx.val.of_pow (by decide)
  have ht := hy.val.of_pow (by decide)
  have he : 0 < (m:ℝ)/((2:ℕ):ℝ) := by
    have : 0 < m := by split at hm <;> omega
    positivity
  have ha : VExact p (ε j*(x+y)) 0 := by
    simpa using (exact_eps p j).val.mul (hv.add_of_lt ht.bound he)
  have hb := hv.sub_of_lt ht.bound he
  have h : JExact ((y/x)^2) m ((m:ℝ)-1) := by
    rw [div_pow]
    simpa only [sub_zero] using hy.div_loss (hx.mono (show (0:ℝ)-1 ≤ 0 by norm_num))
  apply local_zerosIso ha hb
  intro z hz
  have h₁ : z^3 - ε j = ε j * (2*(y/x)/(1-y/x)) := by
    rw [hz,show 1-y/x=(x-y)/x by field_simp [hv.ne]]
    field_simp [hv.ne,hb.ne]
    ring
  cases j
  · exact square_near hw hm h h₁
  · exact prime_near hw hm h h₁

end OrderTriple
end
