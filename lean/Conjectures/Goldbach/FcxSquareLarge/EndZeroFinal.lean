import Conjectures.Goldbach.FcxSquareLarge.EndZeroBound

/-
SPDX-License-Identifier: Apache-2.0
Combine the finite initial intervals with the horizontal estimate.
-/

namespace EndGrid.Verify
open SquareSmall (Form Reduced)

variable {neg : Bool} {z b c k u : ℕ} {g : Form}

lemma indices_min (hk : k ∈ indices z) : 5 ≤ k := by
  unfold indices at hk
  split_ifs at hk <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hk <;> omega

lemma zero_tail (hz : Base neg z) (hg : Reduced neg z g) (ha : g.a = 0)
    (hb : g.b = b) (hp : 0 < b) (he : b ≤ 23) (hlo : 225*b^2 ≤ z) :
    Excluded neg z g := by
  obtain ⟨d,hd,hc,h₁,h₃⟩ := large_part hz hg ha hb
  intro k hk _ hsol
  have hk' := indices_min hk
  have hF : g.F 1 0 = 0 := by simp [Form.F,ha]
  have hH : g.H 1 0 = (b:ℤ)^2 := by simp [Form.H,Form.A,ha,hb]
  apply EndGrid.ordinary (i:=1) (j:=0) (n:=↑(d^k:ℕ)) hsol
  · rw [Witness,hF,hH]
    refine ⟨isCoprime_one_left,?_,horizontal_height hk' hlo hp he h₁⟩
    have hh : 0 < (↑(z^k:ℕ):ℤ) := by have := hz.1; positivity
    rw [abs_zero]
    exact hh.ne
  rw [hF,hH]
  exact horizontal_mod hk' hd hc h₃

def fast (b : ℕ) := 225*b^2 / b^3 + b + 1

lemma short_e (h₃ : (z:ℤ) ≤ 225*g.b^2) (hg : Reduced neg z g) (ha : g.a = 0)
    (hb : 0 < g.b) (hc : 0 ≤ g.c) (hbc : g.c ≤ g.b) :
    0 ≤ SquareSmall.Verify.flip neg g.e ∧ SquareSmall.Verify.flip neg g.e < (fast g.b.natAbs : ℤ) := by
  have hB : 2*g.B = g.b*g.c := by simpa [Form.good,ha] using hg.good
  have hd : 4*g.disc = 4*g.b^3*g.e - 3*g.b^2*g.c^2 := by
    unfold Form.disc Form.A Form.C
    rw [ha]
    linear_combination (2*g.B+g.b*g.c)*hB
  rw [hg.hd] at hd
  have h₁ : 3*g.b^4 ≤ 4*(z:ℤ) := by
    have h := hg.hA
    simp [Form.A,ha] at h
    linarith only [h]
  have h₂ : g.b^2*g.c^2 ≤ g.b^4 := by
    rw [show g.b^4=g.b^2*g.b^2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc hbc 2) (sq_nonneg _)
  have h₄ : 0 ≤ g.b^2*g.c^2 := by positivity
  constructor
  · apply nonneg_of_mul_nonneg_right _ (pow_pos hb 3)
    unfold SquareSmall.Verify.flip
    split_ifs at hd ⊢ <;> linarith only [hd,h₁,h₂,h₄,sq_nonneg (g.b^2)]
  rw [fast,Nat.cast_add,Nat.cast_add,Nat.cast_one,Int.lt_add_one_iff,
    Int.natCast_ediv,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Int.natCast_natAbs,abs_of_pos hb,← sub_le_iff_le_add,
    Int.le_ediv_iff_mul_le (pow_pos hb 3)]
  unfold SquareSmall.Verify.flip
  split_ifs at hd ⊢ <;> linarith only [hd,h₂,h₃,h₄,sq_nonneg (g.b^2)]

theorem finishFast (h : ZeroSpan neg b c 0 u) (he : b ≤ 23) (hu : u = fast b) :
    ZeroPair neg b c := by
  intro z g hz hg ha hb hc hp hc' h₀ _
  by_cases ht : 225*b^2 ≤ z
  · exact zero_tail hz hg ha hb hp he ht
  refine h _ _ hz hg ha hb hc hp hc' h₀ ?_
  have h₃ : (z:ℤ) ≤ 225*g.b^2 := by rw [hb]; exact_mod_cast (not_le.mp ht).le
  have hh := (short_e h₃ hg ha (by omega) (by omega) (by omega)).2
  rwa [hb,Int.natAbs_natCast,← hu] at hh

end EndGrid.Verify
