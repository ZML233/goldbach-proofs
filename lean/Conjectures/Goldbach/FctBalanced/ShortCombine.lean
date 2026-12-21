import Conjectures.Goldbach.FctBalanced.ShortLedger
import Conjectures.Goldbach.FctBalanced.ShortEstimate
import Conjectures.Goldbach.FctBalanced.ShortScale
import Conjectures.Goldbach.FcxSquareSmall.Solution

/-
SPDX-License-Identifier: Apache-2.0
Combination of the arithmetic and height estimates for a shortDominant high power.
-/

namespace ShortGrid
open Real OrderTriple OAI.NumberTheory.Beal
open SquareSmall (Form)
variable {x y z p k : ℕ}

lemma three_small (h : Tight p 3) : 2*3^p ≤ top := by
  have hh : p ≤ 30 := by
    by_contra! h₀
    have hp : (31:ℝ) ≤ p := by exact_mod_cast h₀
    unfold Tight ceiling at h
    norm_num [show (3:ℕ) ∣ 3 by decide, show ¬ (2:ℕ) ∣ 3 by decide] at h
    have he := mul_le_mul_of_nonneg_right hp (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3))
    linarith only [h,he,log_three_gt_d9,log_three_lt_d9]
  exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0 < 3) hh)).trans (by decide)

theorem allowed (hp : 11 ≤ p) (hz : 1 < z) (h : Tight p z) (hn : z ≠ 3) : Base false z := by
  refine ⟨hz,hn,?_⟩
  unfold allowance
  simp only [beq_iff_eq,← Nat.dvd_iff_mod_eq_zero,Bool.false_eq_true,ite_false]
  split_ifs with h₃ h₂ h₂
  · exact edge_three hp hz h h₃
  · exact edge_three hp hz h h₃
  · exact edge hp hz h
  exact edge hp hz h

private theorem initial (he : y^3+z^p=x^2) (hle : y^3 ≤ z^p)
    (hk : 0 < k) (hpk : p=2*k+1)
    (hy : 1 < y) (hz : 1 < z) (hxz : x.Coprime z) (hyz : y.Coprime z) :
    ∃ f : Form, Initial false z (↑(z^k:ℕ)) f := by
  let D : ℤ := ↑(z^k:ℕ)
  have hD : 0 < D := by unfold D; positivity
  have hp : (z:ℤ)^p = z*D^2 := by
    unfold D
    rw [hpk,Nat.cast_pow,pow_succ',Nat.mul_comm 2 k,pow_mul]
  have hc : IsCoprime D (y:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
    exact hyz.symm.pow_left _
  have hcx : IsCoprime D (x:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
    exact hxz.symm.pow_left _
  have he' : (x:ℤ)^2 = (y:ℤ)^3+z*D^2 := by
    rw [← hp]
    exact_mod_cast he.symm
  obtain ⟨f,hf,h₁,h₂,h₃,h₄⟩ := Form.lift hD.ne' hc.symm he'
  refine ⟨f,hf,h₄,h₁,by omega,hD,by omega,?_,by rwa [h₂],
    by rwa [h₃],⟨k,Nat.cast_pow _ _,hk⟩,?_⟩
  · rwa [h₂,h₄,Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
  change f.J^2 ≤ 2*z*D^2
  rw [h₃,mul_assoc,← hp]
  exact_mod_cast (show x^2 ≤ 2*z^p by omega)

theorem shortDominant (hc : ∀ g, Clear false g) (he : y^3+z^p=x^2) (hle : y^3 ≤ z^p)
    (hs : 16*(y^3)^4 < (x^2)^3) (hp : 11 ≤ p) (hp' : p.Prime ∨ p = 25)
    (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (hxy : x.Coprime y) (hxz : x.Coprime z) (hyz : y.Coprime z) : x^2 ≤ top := by
  by_contra! ht
  have ht' : 902576261010649 < x^2 := ht
  have hh : 4096*y^3 ≤ z^p := by
    by_contra! hn
    have h₁ := Nat.pow_le_pow_left (show x^2 ≤ 4097*y^3 by omega) 4
    rw [mul_pow] at h₁
    have h₂ : 4097^4 ≤ 16*x^2 := by omega
    have h₃ := calc
      (x^2)^4 ≤ (16*x^2)*(y^3)^4 := le_trans h₁ (Nat.mul_le_mul_right _ h₂)
      _ = x^2*(16*(y^3)^4) := by ring
      _ < x^2*(x^2)^3 := Nat.mul_lt_mul_of_pos_left hs (by positivity)
      _ = (x^2)^4 := by ring
    exact lt_irrefl _ h₃
  have hb := estimate he hh hp hx hy hz hxy hxz hyz
  have hn : z ≠ 3 := by rintro rfl; have := three_small hb; omega
  obtain ⟨k,hpk⟩ : Odd p := by
    rcases hp' with h|rfl
    · exact h.odd_of_ne_two (by omega)
    decide
  have hi := SquareSmall.eligible hp hp' hpk hz hb.general
  have hl : Large false z k := by
    have hh : top < 2*z^p := by omega
    change top < 2*z*(z^k)^2
    rw [hpk,pow_succ',Nat.mul_comm 2 k,pow_mul] at hh
    rwa [mul_assoc]
  obtain ⟨f,hf⟩ := initial he hle (by omega : 0 < k) hpk hy hz hxz hyz
  obtain ⟨g,hg,hr⟩ := scaled hf
  exact hc g z (allowed hp hz hb hn) hg k hi hl hr

end ShortGrid
