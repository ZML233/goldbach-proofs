import Conjectures.Goldbach.FcxSquareSmall.Catalog

/-
SPDX-License-Identifier: Apache-2.0
Combining the archimedean estimate and the reduced-cubic certificates.
-/

namespace SquareSmall

variable {neg : Bool} {x y z k p : ℕ}

private theorem make_input (he : Orientation neg x y z p) (hk : 0 < k) (hpk : p=2*k+1)
    (hy : 1 < y) (hz : 1 < z) (hxz : x.Coprime z) (hyz : y.Coprime z) :
    ∃ f : Form, Initial neg z (↑(z^k:ℕ)) f ∧ Balanced neg z (↑(z^k:ℕ)) f := by
  let Y : ℤ := if neg then y else -(y:ℤ)
  let d : ℤ := if neg then -(z:ℤ) else z
  let D : ℤ := ↑(z^k:ℕ)
  have hD : 0 < D := by unfold D; positivity
  have hy' : 0 < (y:ℤ) := by omega
  have hY : Y ≠ 0 := by unfold Y; split <;> omega
  have ha : Y.natAbs = y := by unfold Y; split <;> simp
  have hd : d.natAbs = z := by unfold d; split <;> simp
  have hp : (z:ℤ)^p = z*D^2 := by
    unfold D
    rw [hpk,Nat.cast_pow,pow_succ',mul_comm (2:ℕ),pow_mul]
  have hYd : IsCoprime Y d := by rwa [Int.isCoprime_iff_nat_coprime,ha,hd]
  have hc : IsCoprime D Y := by
    rw [Int.isCoprime_iff_nat_coprime,ha,Int.natAbs_natCast]
    exact hyz.symm.pow_left _
  have hcx : IsCoprime D x := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
    exact hxz.symm.pow_left _
  have he' : (x:ℤ)^2 = Y^3+d*D^2 := by
    unfold Y d
    unfold Orientation at he
    split_ifs at he ⊢
    · have ht : (x:ℤ)^2+(z:ℤ)^p=(y:ℤ)^3 := by exact_mod_cast he.1
      linear_combination ht - hp
    have ht : (x:ℤ)^2+(y:ℤ)^3=(z:ℤ)^p := by exact_mod_cast he.1
    linear_combination ht + hp
  obtain ⟨f,hf,h₁,h₂,h₃,h₄⟩ := Form.lift hD.ne' hc.symm he'
  refine ⟨f,⟨hf,h₄,h₁,by omega,hD,by rwa [h₂],by rwa [h₂,h₄],by rwa [h₂],
    by rwa [h₃],⟨k,Nat.cast_pow _ _,hk⟩,?_⟩,?_⟩
  · rw [h₂,h₃,← hp]
    unfold Orientation at he
    unfold Y
    split_ifs at he ⊢
    · refine ⟨hy',?_⟩
      rw [mul_assoc, ← hp]
      exact_mod_cast (show y^3 ≤ 2*z^p by omega)
    exact_mod_cast (show x^2 ≤ z^p by omega)
  rintro rfl
  rw [h₂,h₃,← hp]
  change x^2+y^3=z^p ∧ x^2 ≤ y^3 at he
  simp only [Y,Bool.false_eq_true,ite_false,abs_neg,abs_of_pos hy']
  exact_mod_cast (show 2*x^2 ≤ z^p ∧ z^p ≤ 2*y^3 by omega)

theorem high (hAll : ∀ neg g, Clear neg g) (hp : 11 ≤ p) (hp' : p.Prime ∨ p = 25)
    (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (hxy : x.Coprime y) (hxz : x.Coprime z) (hyz : y.Coprime z)
    (he : Orientation neg x y z p) :
    max (x^2) (max (y^3) (z^p)) ≤ top := by
  obtain ⟨k,hpk⟩ : Odd p := by
    rcases hp' with h|h
    · exact h.odd_of_ne_two (by omega)
    rw [h]
    decide
  by_contra! hh
  obtain ⟨hb,hi,hl⟩ := catalog he hp hp' hpk hx hy hz hxy hxz hyz (by omega)
  obtain ⟨f,hf,hm⟩ := make_input he (by omega : 0 < k) hpk hy hz hxz hyz
  obtain ⟨g,hg,hr⟩ := hf.reduce hm
  exact hAll neg g z hb hg k hi hl hr

end SquareSmall
