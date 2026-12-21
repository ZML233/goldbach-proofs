import Conjectures.Goldbach.FctBalanced.MarkJet

/-
SPDX-License-Identifier: Apache-2.0
At the dyadic place the two long directions coincide modulo two.
We retain the exact derivative loss after separating the directions.
-/
noncomputable section
namespace SquareProfile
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

end SquareProfile
end
