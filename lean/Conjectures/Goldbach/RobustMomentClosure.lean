import Mathlib

/-! Finite normalized error transport only. No arithmetic estimate is asserted. -/
namespace MobiusRobustClosure20261213

theorem robust_normalized_square_closure
    (p pj a denom q l h q0 l0 h0 kappa c tau e1 e2 eh e4 em xi : ℝ)
    (ht : 0 < tau)
    (hp : p ≤ pj + a) (ha : a ≤ c + e4) (hm : kappa - em ≤ denom)
    (hbridge : 4*tau*pj ≤ q + 2*tau*l + tau^2*h)
    (hl : l ≤ l0 + e1) (hq : q ≤ q0 + e2) (hh : h ≤ h0 + eh)
    (hmodel : q0 + 2*tau*l0 + tau^2*h0 ≤ 4*tau*(kappa/6-c-xi))
    (hbudget : e2 + 2*tau*e1 + tau^2*eh + 4*tau*e4 + (2*tau/3)*em ≤ 4*tau*xi) :
    p ≤ denom / 6 := by
  have h2 : 0 ≤ 2*tau := by positivity
  have h4 : 0 ≤ 4*tau := by positivity
  have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*tau/3 by positivity)
  have hmain : 4*tau*p ≤ 4*tau*(kappa/6-em/6) := by
    have hl' := mul_le_mul_of_nonneg_left hl h2
    have hh' := mul_le_mul_of_nonneg_left hh (sq_nonneg tau)
    have ha' := mul_le_mul_of_nonneg_left ha h4
    have hp' := mul_le_mul_of_nonneg_left hp h4
    nlinarith [hbridge, hmodel, hbudget]
  by_contra hfail
  have hgt : denom/6 < p := lt_of_not_ge hfail
  have hprod := mul_pos ht (sub_pos.mpr hgt)
  nlinarith [hmain, hm']

theorem min_square_kernel_transport
    (q q0 v0 e2 e3 r0 r1 : ℝ)
    (hq : q ≤ q0 + e2) (hq0 : q0 ≤ v0/3 + r1)
    (hv : q ≤ v0/3 + e3/3 + r0) :
    q ≤ v0/3 + min (e2+r1) (e3/3+r0) := by
  rcases le_total (e2+r1) (e3/3+r0) with h | h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right h]
    linarith

theorem direct_normalized_positive_closure
    (p p0 a denom kappa c ep e4 em xi : ℝ)
    (hp : p ≤ p0 + ep + a) (ha : a ≤ c + e4)
    (hm : kappa-em ≤ denom) (hmodel : p0 ≤ kappa/6-c-xi)
    (hbudget : ep + e4 + em/6 ≤ xi) : p ≤ denom/6 := by
  linarith

theorem feasible_mean_square_cap
    (l h q hcap qcap : ℝ)
    (hcauchy : l^2 ≤ h*q) (hh : h ≤ hcap) (hq : q ≤ qcap)
    (hq0 : 0 ≤ q) (hhcap : 0 ≤ hcap) : l^2 ≤ hcap*qcap := by
  exact hcauchy.trans ((mul_le_mul_of_nonneg_right hh hq0).trans
    (mul_le_mul_of_nonneg_left hq hhcap))

theorem balanced_positive_part_model
    (p h tau : ℝ) (hh : 0 < h) :
    4*tau*p ≤ 4*p^2/h + tau^2*h := by
  have he : (4*p^2/h)*h = 4*p^2 := by field_simp
  have hs := sq_nonneg (tau*h-2*p)
  have hm : 0 ≤ (4*p^2/h + tau^2*h - 4*tau*p)*h := by
    nlinarith
  have hd : 0 ≤ 4*p^2/h + tau^2*h - 4*tau*p :=
    (mul_nonneg_iff_of_pos_right hh).mp hm
  linarith

theorem nonpositive_mean_does_not_close
    (h : ℝ) (hh : 18/100 ≤ h) :
    0 ≤ 4*(37/100 : ℝ)^2/h ∧
    3*(4*(37/100 : ℝ)^2/h) < 378 ∧
    (54/100 : ℝ)/6 < 37/100 := by
  have hpos : 0 < h := by linarith
  constructor
  · positivity
  constructor
  · have hn : 3*(4*(37/100 : ℝ)^2) < 378*h := by nlinarith [hh]
    have hv := (div_lt_iff₀ hpos).2 hn
    simpa only [mul_div_assoc] using hv
  · norm_num

theorem negative_mean_model_energy
    (p a h tau : ℝ) (hh : 0 < h) :
    4*tau*p ≤ (2*p+a)^2/h - 2*tau*a + tau^2*h := by
  have he : ((2*p+a)^2/h)*h = (2*p+a)^2 := by field_simp
  have hs := sq_nonneg (tau*h-(2*p+a))
  have hm : 0 ≤ ((2*p+a)^2/h - 2*tau*a + tau^2*h - 4*tau*p)*h := by
    nlinarith
  have hd : 0 ≤ (2*p+a)^2/h - 2*tau*a + tau^2*h - 4*tau*p :=
    (mul_nonneg_iff_of_pos_right hh).mp hm
  linarith

theorem negative_four_model_with_cap
    (h : ℝ) (hh : 18/100 ≤ h) :
    (-4 : ℝ)^2 ≤ h*((2*(37/100 : ℝ)+4)^2/h) ∧
    3*((2*(37/100 : ℝ)+4)^2/h) < 378 ∧
    (54/100 : ℝ)/6 < 37/100 := by
  have hpos : 0 < h := by linarith
  have he : h*((2*(37/100 : ℝ)+4)^2/h) = (2*(37/100 : ℝ)+4)^2 := by
    field_simp
  constructor
  · rw [he]
    norm_num
  constructor
  · have hn : 3*((2*(37/100 : ℝ)+4)^2) < 378*h := by nlinarith [hh]
    have hv := (div_lt_iff₀ hpos).2 hn
    simpa only [mul_div_assoc] using hv
  · norm_num

end MobiusRobustClosure20261213

theorem Conjectures.Goldbach.RobustMomentClosure :
    (by
  classical
  exact ∀ (p pj a denom q l h q0 l0 h0 kappa c tau e1 e2 eh e4 em xi : ℝ),
    0 < tau → p ≤ pj + a → a ≤ c + e4 → kappa - em ≤ denom →
    4*tau*pj ≤ q + 2*tau*l + tau^2*h →
    l ≤ l0 + e1 → q ≤ q0 + e2 → h ≤ h0 + eh →
    q0 + 2*tau*l0 + tau^2*h0 ≤ 4*tau*(kappa/6 - c - xi) →
    e2 + 2*tau*e1 + tau^2*eh + 4*tau*e4 + (2*tau/3)*em ≤ 4*tau*xi →
    p ≤ denom/6) := by
  intro p pj a denom q l h q0 l0 h0 kappa c tau e1 e2 eh e4 em xi
  intro ht hp ha hm hbridge hl hq hh hmodel hbudget
  exact MobiusRobustClosure20261213.robust_normalized_square_closure
    p pj a denom q l h q0 l0 h0 kappa c tau e1 e2 eh e4 em xi
    ht hp ha hm hbridge hl hq hh hmodel hbudget
