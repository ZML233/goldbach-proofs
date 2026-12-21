import Conjectures.Goldbach.FctBalanced.Valuation

/-
SPDX-License-Identifier: Apache-2.0
An intermediate coordinate of degree three, and its differential.
-/
noncomputable section
namespace SquareProfile
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

section
variable {K : Type*} [Field K] {Y a e : K}

def W (a : K) := 4*a^3/A a

lemma W_A (ha : A a ≠ 0) : W a * A a = 4*a^3 := div_mul_cancel₀ _ ha

lemma W_B (ha : A a ≠ 0) : (W a - 27) * A a = B a := by
  rw [sub_mul,W_A ha,B]

lemma Point.quartic (v : Point Y a e) (ha : A a ≠ 0) :
    256*(W a - 27)^3 = Y*W a^4 := by
  apply mul_right_cancel₀ (pow_ne_zero 4 ha)
  calc
    _ = 256*(A a*((W a-27)*A a)^3) := by ring
    _ = _ := by rw [W_B ha,v.rel,mul_assoc Y,← mul_pow,W_A ha]; ring

end

variable {p : ℕ} [Fact p.Prime] {Y a e t : PadicAlgCl p} {x y n h k b d f r w m l : ℝ}

lemma vW (h2 : VExact p (2 : PadicAlgCl p) w) (ha : VExact p a h)
    (hA : VExact p (A a) k) : VExact p (W a) (2*w+3*h-k) := by
  simpa [W] using ((v4 h2).mul (ha.pow 3)).div hA

lemma vW27 (hA : VExact p (A a) k) (hB : VExact p (B a) b) :
    VExact p (W a-27) (b-k) := by
  have h := hB.div hA
  rwa [← W_B hA.ne,mul_div_cancel_right₀ _ hA.ne] at h

lemma j4 (h2 : VExact p (2 : PadicAlgCl p) w) : JExact (4 : PadicAlgCl p) (2*w) (2*w-1) :=
  exactJet ((JExact.two_of h2).pow_loss 2) (by norm_num) (by norm_num) (by norm_num)

lemma j256 (h2 : VExact p (2 : PadicAlgCl p) w) :
    JExact (256 : PadicAlgCl p) (8*w) (8*w-1) :=
  exactJet ((JExact.two_of h2).pow_loss 8) (by norm_num) (by norm_num) (by norm_num)

lemma through_quartic {u : ℝ} (h2 : VExact p (2 : PadicAlgCl p) w)
    (hY : JExact Y m (m-1)) (ht : VExact p t d) (hf : VExact p (t-27) f)
    (he : 256*(t-27)^3 = Y*t^4) (hu : VExact p (t-108) u)
    (hl : l ≤ f-1) (hr : l ≤ min d 0) : JExact t d (l + d - u) := by
  have hv := j256 h2
  have hm : 8*w+3*f = m+4*d := by
    have h := hv.val.mul (hf.pow 3)
    rw [he] at h
    simpa using h.unique (hY.val.mul (ht.pow 4))
  refine ⟨ht,fun j => ?_⟩
  have h27 : j.Proxy (27:PadicAlgCl p) 0 0 := by simpa using constant (p:=p) j 27
  have hj := (j.proxy (ht.bound.mono (min_le_left d 0))).sub (h27.mono (min_le_right d 0))
  have h₁ := solve_power hv.val.bound hf.bound (hv.der j) hj.err (numer (p:=p) 3)
    (l:=8*w+2*f+l) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; exact le_min_iff.mp hr)
  have h₂ := solve_power hY.val.bound ht.bound (hY.der j) (j.proxy ht.bound).err (numer (p:=p) 4)
    (l:=8*w+2*f+l) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  rw [he] at h₁
  have hb := (h₁.sub h₂).mul ht.coe.bound
  have hx := ((hv.val.mul (hf.pow 2)).mul hu).coe
  refine cancel hx (hb.congr ?_) (by push_cast; linarith)
  have hc := congrArg (algebraMap (PadicAlgCl p) ℂ_[p]) he
  simp only [PadicComplex.coe_eq,map_mul,map_sub,map_pow,map_ofNat] at hc ⊢
  norm_num
  linear_combination 4*j.D t * hc
lemma jet_quartic (h2 : VExact p (2 : PadicAlgCl p) w)
    (hY : JExact Y m (m-1)) (ht : VExact p t d) (hf : VExact p (t-27) f)
    (he : 256*(t-27)^3 = Y*t^4) (hd : d < 2*w)
    (hl : l ≤ f-1) (hr : l ≤ min d 0) : JExact t d l := by
  have hu : VExact p (t-108) d := by
    have he' : VBound p (108:PadicAlgCl p) (2*w) := by
      convert (v4 h2).bound.mul (numer (p:=p) 27) using 1 <;> norm_num
    exact ht.sub_of_lt he' hd
  simpa using through_quartic h2 hY ht hf he hu hl hr

end SquareProfile
end
