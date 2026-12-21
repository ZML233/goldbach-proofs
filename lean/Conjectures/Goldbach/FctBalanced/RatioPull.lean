import Conjectures.Goldbach.FctBalanced.Ratio

/-
SPDX-License-Identifier: Apache-2.0
Pulling back through the cubic, with the two different derivative
estimates for A used on opposite sides of the unit circle.
-/
noncomputable section
namespace SquareProfile
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
variable {p : ℕ} [Fact p.Prime] {Y a e : PadicAlgCl p} {x y n h k b d f r w m l z u : ℝ}

lemma A_proxy (j : Jet p) (ha : VBound p a u) (hu : u ≤ 0) :
    j.Proxy (A a) (↑(2*(a-1) : PadicAlgCl p)*j.D a) (2*u) := by
  have hc : j.Proxy (2 : PadicAlgCl p) 0 0 := by simpa using constant (p:=p) j 2
  have hp := (j.proxy ha).pow 2
  push_cast at hp
  have hq := (hp.sub ((hc.mul (j.proxy ha)).mono (by linarith))).add (hc.mono (by linarith))
  unfold A
  convert hq using 1
  simp only [PadicComplex.coe_eq,map_sub,map_mul,map_one,map_ofNat]
  norm_num
  ring

lemma pull_ratio (h2 : VExact p (2 : PadicAlgCl p) w)
    (ha : VExact p a h) (hA : VExact p (A a) k) (hL : VExact p (L a) z)
    (hj : JExact (W a) d (d-r))
    (hu : u ≤ 0) (hu' : u ≤ h) (h₀ : z-m ≤ 2*u)
    (h₁ : z-m ≤ k-r) (h₂ : z-m ≤ k-1) :
    JExact a h (h-m) := by
  have hd := hj.val.unique (vW h2 ha hA)
  refine ⟨ha,fun j => ?_⟩
  have hl := solve_power (j4 h2).val.bound ha.bound ((j4 h2).der j)
    (j.proxy ha.bound).err (numer (p:=p) 3) (l:=d+z-m)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  have hr := ((j.proxy hj.val.bound).mul (A_proxy j (ha.bound.mono hu') hu)).err.mono
    (show d+z-m ≤ d+2*u by linarith)
  have hr' := (hA.coe.bound.mul (hj.der j)).mono (show d+z-m ≤ k+(d-r) by linarith)
  rw [← W_A hA.ne] at hl
  have hb := ((hr.add hr').sub hl).mul ha.coe.bound
  have hx := (hj.val.mul hL).coe
  refine cancel hx (hb.congr ?_) (by linarith)
  have hc := congrArg (algebraMap (PadicAlgCl p) ℂ_[p]) (W_A hA.ne)
  simp only [L,A,PadicComplex.coe_eq,map_mul,map_sub,map_add,map_pow,map_one,map_ofNat] at hc ⊢
  norm_num
  linear_combination 3*j.D a * hc

lemma pull_A (h2 : VExact p (2 : PadicAlgCl p) w)
    (ha : VExact p a h) (hA : VExact p (A a) k) (hL : VExact p (L a) z)
    (hj : JExact (W a) d (d-r)) (hh : 0 ≤ h)
    (h₀ : z ≤ m) (h₁ : z ≤ k) (hl : 1 ≤ m) (hr : r ≤ m) :
    JExact (A a) k (k-m) := by
  have ht := pull_ratio h2 ha hA hL hj (m:=m) le_rfl hh (by linarith) (by linarith) (by linarith)
  have he := (j4 h2).mono (show 2*w-m ≤ 2*w-1 by linarith)
  have hv := hj.mono (show d-m ≤ d-r by linarith)
  have hh' := (he.mul_loss (ht.pow_loss 3)).div_loss hv
  rw [← W_A hA.ne,mul_div_cancel_left₀ _ hv.val.ne] at hh'
  have he' := hh'.val.unique hA
  rwa [he'] at hh'

lemma pull_small (h2 : VExact p (2 : PadicAlgCl p) w) (hw : 0 ≤ w)
    (ha : VExact p a h) (hh : h < 0) (hA : VExact p (A a) (2*h))
    (hj : JExact (W a) d (d-r)) (hr : w ≤ r) (hl : 1 ≤ r) :
    JExact (A a) (2*h) (2*h-(r-w)) := by
  have hL : VExact p (L a) (2*h) := by
    have h6 : VBound p (6 : PadicAlgCl p) 0 := by simpa using numer (p:=p) 6
    have hx : VExact p (a^2) (2*h) := by simpa using ha.pow 2
    exact (hx.sub_of_lt ((v4 h2).mul ha).bound (by linarith)).add_of_lt h6 (by linarith)
  have he := pull_ratio h2 ha hA hL hj hh.le le_rfl (m:=r) (by linarith)
    (by linarith) (by linarith)
  refine ⟨hA,fun j => ?_⟩
  have ht := (h2.mul (ha.sub_of_lt VExact.one.bound hh)).coe.bound
  exact ((A_proxy j ha.bound hh.le).der_iff (by linarith)).mpr
    ((ht.mul (he.der j)).mono (by linarith))

end SquareProfile
end
