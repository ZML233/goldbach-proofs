import Conjectures.Goldbach.FcxSquareSmall.Ledger
import Conjectures.Goldbach.FcxSquareSmall.Limits
import Conjectures.Goldbach.FcxSquareSmall.Exceptional

/-
SPDX-License-Identifier: Apache-2.0
From the absolute height estimate to the integral list of exponents and bases.
-/

namespace SquareSmall
open Real OrderTriple OAI.NumberTheory.Beal

variable {neg : Bool} {x y z k p : ℕ}

theorem eligible (hp : 11 ≤ p) (hp' : p.Prime ∨ p = 25)
    (hpk : p = 2*k+1) (hz : 1 < z) (h : inRange neg p z) : k ∈ indices z := by
  have h₁ : ∀ i : Fin 63, 11 ≤ i.val → (i.val.Prime ∨ i.val = 25) →
      i.val / 2 ∈ [5,6,8,9,11,12,14,15,18,20,21,23,26,29,30] := by decide +kernel
  have ht : p ≤ 62 := range_p hp hz h
  have hw := h₁ ⟨p,by omega⟩ hp hp'
  change p/2 ∈ _ at hw
  rw [show p/2=k by omega] at hw
  have h₁₃ : 13 ≤ p → z ≤ 2123 := fun he => range_13 he hz h
  have h₁₇ : 17 ≤ p → z ≤ 68 := fun he => range_17 he hz h
  have h₁₉ : 19 ≤ p → z ≤ 31 := fun he => range_19 he hz h
  have h₂₃ : 23 ≤ p → z ≤ 12 := fun he => range_23 he hz h
  have h₂₉ : 29 ≤ p → z ≤ 6 := fun he => range_29 he hz h
  have h₃₁ : 31 ≤ p → z ≤ 5 := fun he => range_31 he hz h
  have h₃₇ : 37 ≤ p → z ≤ 3 := fun he => range_37 he hz h
  have h₄₃ : 43 ≤ p → z ≤ 2 := fun he => range_43 he hz h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  unfold indices
  split_ifs <;> simp only [List.mem_cons,List.not_mem_nil,or_false] <;> omega

theorem allowed (hp : 11 ≤ p) (hz : 1 < z) (h : inRange neg p z) (hn : z ≠ 3) :
    Base neg z := by
  refine ⟨hz,hn,?_⟩
  unfold allowance
  simp only [beq_iff_eq,← Nat.dvd_iff_mod_eq_zero]
  cases neg
  · simp only [Bool.false_eq_true,ite_false]
    split_ifs with h₃ h₂ h₂
    · exact range_power_even_three hp hz h h₂ h₃
    · exact range_power_three hp hz h h₃
    · exact range_power_even hp hz h h₂
    exact range_power hp hz h
  simp only
  split_ifs with h₃ h₂ h₂
  · exact range_cube_even_three hp hz h h₂ h₃
  · exact range_cube_three hp hz h h₃
  · exact range_cube_even hp hz h h₂
  exact range_cube hp hz h

private theorem three_small (h : inRange false p 3) : 3^p ≤ (top : ℕ) := by
  have hh : p ≤ 30 := by
    by_contra! h₀
    have hp : (31:ℝ) ≤ p := by exact_mod_cast h₀
    unfold inRange limitIso at h
    norm_num [show (3:ℕ) ∣ 3 by decide,show ¬ (2:ℕ) ∣ 3 by decide] at h
    have he := mul_le_mul_of_nonneg_right hp (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3))
    linarith only [h,he,log_three_gt_d9,log_three_lt_d9]
  exact (Nat.pow_le_pow_right (by decide : 0 < 3) hh).trans (by decide)

def Orientation (neg : Bool) (x y z p : ℕ) : Prop :=
  if neg then x^2+z^p=y^3 ∧ x^2 ≤ z^p else x^2+y^3=z^p ∧ x^2 ≤ y^3

lemma Orientation.maximum (he : Orientation neg x y z p) :
    max (y^3) (max (z^p) (x^2)) ≤ (if neg then 2 else 1)*z^p := by
  unfold Orientation at he
  split_ifs at he ⊢ <;> omega

private lemma analytic (he : Orientation neg x y z p)
    (hp : 11 ≤ p) (ho : Odd p) (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (hxy : x.Coprime y) (hxz : x.Coprime z) (hyz : y.Coprime z) :
    inRange neg p z := by
  have hx' : 0 < x := by omega
  have hy' : 0 < y := by omega
  have hz' : 0 < z := by omega
  let X : ℤ := if neg then ↑(x^2:ℕ) else -↑(x^2:ℕ)
  let Z : ℤ := -↑(z^p:ℕ)
  have hs : Signed (y^3) (z^p) (x^2) X Z := by
    refine ⟨⟨pow_pos hy' _,pow_pos hz' _,pow_pos hx' _,
      (hyz.pow_left _).pow_right _,(hxz.symm.pow_left _).pow_right _,
      (hxy.symm.pow_left _).pow_right _,?_⟩,?_,?_,?_⟩
    · unfold Orientation at he; split at he <;> omega
    · unfold X; split <;> omega
    · unfold Z; omega
    unfold X Z
    unfold Orientation at he
    split_ifs at he ⊢ <;> omega
  apply range_of_signature neg hp hx' hy' hz' hs _ he.maximum
  unfold X Z
  unfold Orientation at he
  split_ifs at he ⊢
  · rw [show (-3:ℤ)*↑(x^2:ℕ)*(-↑(z^p:ℕ)) = ↑(3*x^2*z^p:ℕ) by push_cast; ring,
      Int.isSquare_natCast_iff]
    exact SplitCase.nonsquare hp ho hx' hz' hxz he.1
  rintro ⟨v,hv⟩
  have hneg : (-3:ℤ)*(-↑(x^2:ℕ))*(-↑(z^p:ℕ)) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by decide) (by exact neg_lt_zero.mpr (by positivity)))
      (neg_lt_zero.mpr (by positivity))
  exact (not_lt_of_ge (mul_self_nonneg v)) (hv ▸ hneg)

theorem catalog (he : Orientation neg x y z p) (hp : 11 ≤ p)
    (hp' : p.Prime ∨ p = 25) (hpk : p = 2*k+1) (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (hxy : x.Coprime y) (hxz : x.Coprime z) (hyz : y.Coprime z)
    (hm : top < max (y^3) (max (z^p) (x^2))) :
    Base neg z ∧ k ∈ indices z ∧ Large neg z k := by
  have ho : Odd p := ⟨k,hpk⟩
  have h := analytic he hp ho hx hy hz hxy hxz hyz
  have ht := hm.trans_le he.maximum
  have hn : z ≠ 3 := by
    rintro rfl
    cases neg
    · exact (not_lt_of_ge (three_small h)) (by simpa using ht)
    have hs := SplitCase.nonsquare hp ho (by omega : 0 < x) (by decide : 0 < 3) hxz
      (show x^2+3^p=y^3 from he.1)
    refine hs ⟨x*3^(k+1),?_⟩
    rw [hpk]
    ring
  refine ⟨allowed hp hz h hn,eligible hp hp' hpk hz h,?_⟩
  unfold Large limit
  rw [hpk,show z^(2*k+1)=z*(z^k)^2 by rw [pow_succ',mul_comm (2:ℕ),pow_mul],← mul_assoc] at ht
  exact ht

end SquareSmall
