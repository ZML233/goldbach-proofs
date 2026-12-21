import Conjectures.Goldbach.FcxValues.PositiveLift
import Conjectures.Goldbach.FcxValues.Estimate
import Conjectures.Goldbach.FcxValues.GSBand46A
import Conjectures.Goldbach.FcxValues.GSBand37A
import Conjectures.Goldbach.FcxValues.GSBand37B
import Conjectures.Goldbach.FcxValues.GSBand37C
import Conjectures.Goldbach.FcxValues.EndApply
import Conjectures.Goldbach.FcxValues.HighBuiltp

/-
Adapted from Conjectures.Goldbach.FcxSquareSum.PositiveApply.
-/

/-
SPDX-License-Identifier: Apache-2.0
Both orderings with positive discriminant.
The estimate for the sum of a square and a cube follows FcxSquareLarge.PowerSum.
-/
namespace LargeProfile.Extended

theorem neg_table : Table false :=
  ⟨GSBand46A,Band.join GSBand37A (Band.join GSBand37B GSBand37C)⟩

end LargeProfile.Extended

namespace PositiveGrid
open Real OrderTriple OAI.NumberTheory.Beal

variable {x y z p : ℕ}

private lemma estimate (he : x^2+y^3=z^p) (hp : 11 ≤ p)
    (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (hxy : x.Coprime y) (hxz : x.Coprime z) (hyz : y.Coprime z) :
    inRange false p z := by
  have hx' : 0 < x := by omega
  have hy' : 0 < y := by omega
  have hz' : 0 < z := by omega
  let X : ℤ := -↑(x^2:ℕ)
  let Z : ℤ := -↑(z^p:ℕ)
  have hs : Signed (y^3) (z^p) (x^2) X Z := by
    refine ⟨⟨pow_pos hy' _,pow_pos hz' _,pow_pos hx' _,
      (hyz.pow_left _).pow_right _,(hxz.symm.pow_left _).pow_right _,
      (hxy.symm.pow_left _).pow_right _,by omega⟩,?_,?_,?_⟩
    · unfold X; omega
    · unfold Z; omega
    unfold X Z; omega
  apply range_of_signature false hp hx' hy' hz' hs _ (by simp; omega)
  rintro ⟨v,hv⟩
  have hneg : -3 * X * Z < 0 := by
    unfold X Z
    exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by decide)
      (neg_lt_zero.mpr (by positivity))) (neg_lt_zero.mpr (by positivity))
  exact (not_lt_of_ge (mul_self_nonneg v)) (hv ▸ hneg)

theorem power (hAll : ∀ g, Verify.Clear g)
    (hp : 11 ≤ p) (hp' : p.Prime ∨ p = 25)
    (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (hxy : x.Coprime y) (hxz : x.Coprime z) (hyz : y.Coprime z)
    (he : x^2+y^3=z^p) : z^p ≤ 902576261010649 := by
  have hr := estimate he hp hx hy hz hxy hxz hyz
  have hb := range_power hp hz hr
  have he' : (x:ℤ)^2 = (-(y:ℤ))^3+(z:ℤ)^p := by
    have ht : (x:ℤ)^2 + (y:ℤ)^3 = (z:ℤ)^p := by exact_mod_cast he
    linear_combination ht
  by_contra! h
  exact dominant hAll hp hp' hy hz hxz hyz (by simp) he' hr (by omega) (by omega) (by omega)

theorem sum (hAll : ∀ g, Verify.Clear g)
    (hp : 11 ≤ p) (hp' : p.Prime ∨ p = 25)
    (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (hxy : x.Coprime y) (hxz : x.Coprime z) (hyz : y.Coprime z)
    (he : y^3+z^p=x^2) : x^2 ≤ 902576261010649 := by
  have he' : (x:ℤ)^2 = (y:ℤ)^3+(z:ℤ)^p := by exact_mod_cast he.symm
  by_cases hle : y^3 ≤ z^p
  · have hr := SumGrid.estimate he hle hp hx hy hz hxy hxz hyz
    have hb := SumGrid.edge hp hz hr
    by_contra! h
    exact dominant hAll hp hp' hy hz hxz hyz (by simp) he' hr.general
      (by omega) (by omega) (by omega)
  have hn := le_of_not_ge hle
  by_cases h₀ : 16*(z^p)^4 < (x^2)^3
  · exact HighGrid.One.high
      (HighGrid.Verify.clear_all HighGrid.Verify.pdone HighGrid.Verify.pzero)
      hp hp' hx hy hz hxy hxz hyz he (by omega) (by omega) hn h₀
  obtain ⟨hb,ht,hu⟩ := LargeProfile.Bounds.caps LargeProfile.Extended.neg_table
    hp hp' hx hy hz hxy hxz hyz he hn
  by_contra! h
  have hs := (Nat.pow_le_pow_left (show y^3 ≤ x^2 by omega) 3).trans (not_lt.mp h₀)
  have h₂ : 2^35 < z^p := by
    by_contra! hl
    have hc : 902576261010649^3 ≤ 16*(2^35)^4 := (Nat.pow_le_pow_left h.le _).trans
      ((not_lt.mp h₀).trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hl _)))
    exact (by decide +kernel : ¬(902576261010649^3 ≤ 16*(2^35)^4)) hc
  exact exclude hAll hp hp' hy hz hxz hyz (by simp) he' hb ht he.ge hn hu hs h₂

end PositiveGrid
