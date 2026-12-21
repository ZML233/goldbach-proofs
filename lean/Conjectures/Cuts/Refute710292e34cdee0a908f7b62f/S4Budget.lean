import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Defs

noncomputable section
open Finset MeasureTheory Filter V17 Real
open scoped Classical
namespace SM4

def lp (r : ℝ) := max 0 (Real.log r)

lemma lp_basic {t : ℝ} (ht : 0 < t) (x : ℝ) : x ≤ exp (t + lp x ^ 2 / t) := by
  by_cases hx : 0 < x
  · apply (Real.log_le_iff_le_exp hx).mp
    refine (le_max_right (0:ℝ) (Real.log x)).trans ?_
    change lp x ≤ _
    field_simp
    nlinarith [sq_nonneg (lp x - t),sq_nonneg t]
  exact (not_lt.mp hx).trans (exp_pos _).le

lemma lp_rare {t : ℝ} (ht : 0 < t) (x : ℝ) :
    x ≤ exp (-4*t + lp x ^ 2 / t + if exp (-4*t) ≤ x then 5*t else 0) := by
  split
  · rw [show -4*t + lp x ^ 2 / t + 5*t = t + lp x ^ 2 / t by ring]
    exact lp_basic ht x
  · rename_i h
    rw [add_zero]
    exact (not_le.mp h).le.trans (exp_le_exp.mpr (le_add_of_nonneg_right (by positivity)))

lemma lp_head {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) :
    u ≤ exp (t + u / t) := by
  rw [exp_add]
  have h1 : t ≤ exp t := by linarith [Real.add_one_le_exp t]
  have h2 : u/t ≤ exp (u/t) := by linarith [Real.add_one_le_exp (u/t)]
  calc
    u = t*(u/t) := by field_simp
    _ ≤ _ := mul_le_mul h1 h2 (by positivity) (exp_pos _).le

lemma lp_sum {t u v w r : ℝ} (ht : 0 < t) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hr : 0 ≤ r) :
    Real.log (1 + u*v*w*r) ≤
      (1 + u + lp v ^ 2 + lp w ^ 2 + lp r ^ 2) / t +
        (if exp (-4*t) ≤ r then 5*t else 0) := by
  let b := if exp (-4*t) ≤ r then 5*t else 0
  have hb : 0 ≤ b := by unfold b; split <;> positivity
  let z := (u + lp v ^ 2 + lp w ^ 2 + lp r ^ 2) / t + b
  have hz : 0 ≤ z := by unfold z; positivity
  have hh : u*v*w*r ≤ exp (-t)*exp z := by
    have hh := mul_le_mul (mul_le_mul (mul_le_mul (lp_head ht hu) (lp_basic ht v) hv
      (exp_pos _).le) (lp_basic ht w) hw (by positivity)) (lp_rare ht r) hr (by positivity)
    refine hh.trans (le_of_eq ?_)
    rw [← exp_add, ← exp_add, ← exp_add, ← exp_add]
    congr 1
    unfold z b
    ring
  have ht' : exp (-t) ≤ 1/t := by
    rw [Real.exp_neg,one_div]
    exact (inv_le_inv₀ (exp_pos _) ht).mpr (by linarith [Real.add_one_le_exp t])
  have hi : 1 + exp (-t) ≤ exp (1/t) := by linarith [Real.add_one_le_exp (1/t)]
  have hm := mul_le_mul_of_nonneg_right hi (exp_pos z).le
  rw [add_mul, one_mul, ← Real.exp_add (1/t) z] at hm
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  refine (add_le_add (Real.one_le_exp_iff.mpr hz) hh).trans (hm.trans ?_)
  exact le_of_eq (by unfold z b; congr 1; ring)

lemma budget {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {u v w r A : Y → ℝ} {t C : ℝ} (ht : 0 < t)
    (hu : Integrable u ν) (hv : Integrable (fun y => lp (v y) ^ 2) ν)
    (hw : Integrable (fun y => lp (w y) ^ 2) ν) (hr : Integrable (fun y => lp (r y) ^ 2) ν)
    (hm : Measurable r) (ha : Integrable A ν)
    (eu : (∫ y, u y ∂ν) ≤ C) (ev : (∫ y, lp (v y)^2 ∂ν) ≤ C)
    (ew : (∫ y, lp (w y)^2 ∂ν) ≤ C) (er : (∫ y, lp (r y)^2 ∂ν) ≤ C)
    (hb : ν.real {y | exp (-4*t) ≤ r y} ≤ 1 / t^2)
    (h : ∀ᵐ y ∂ν, 0 ≤ u y ∧ 0 ≤ v y ∧ 0 ≤ w y ∧ 0 ≤ r y ∧
      A y ≤ Real.log (1+u y*v y*w y*r y)) :
    (∫ y, A y ∂ν) ≤ (6 + 4*C)/t := by
  let S := {y | exp (-4*t) ≤ r y}
  have hs : MeasurableSet S := measurableSet_le measurable_const hm
  let U := fun y => 1 + u y + lp (v y)^2 + lp (w y)^2 + lp (r y)^2
  have h1 : Integrable (fun y => 1 + u y) ν := (integrable_const _).add hu
  have h2 : Integrable (fun y => 1 + u y + lp (v y)^2) ν := h1.add hv
  have h3 : Integrable (fun y => 1 + u y + lp (v y)^2 + lp (w y)^2) ν := h2.add hw
  have hU : Integrable U ν := h3.add hr
  have hI : Integrable (S.indicator (1 : Y → ℝ)) ν := (integrable_const _).indicator hs
  have hi : (∫ y, A y ∂ν) ≤ ∫ y, U y/t + 5*t*S.indicator (1 : Y → ℝ) y ∂ν := by
    refine integral_mono_ae ha ((hU.div_const t).add (hI.const_mul _)) ?_
    filter_upwards [h] with y hy
    obtain ⟨pu,pv,pw,pr,hp⟩ := hy
    refine hp.trans ((lp_sum ht pu pv pw pr).trans (le_of_eq ?_))
    simp [U, S, Set.indicator, mul_ite]
  rw [integral_add (hU.div_const _) (hI.const_mul _), integral_div,
    integral_const_mul,integral_indicator_one hs] at hi
  have hle : (∫ y, U y ∂ν) ≤ 1+4*C := by
    unfold U
    rw [integral_add h3 hr,integral_add h2 hw,integral_add h1 hv,
      integral_add (integrable_const _) hu,integral_const,probReal_univ,one_smul]
    linarith
  refine hi.trans ((add_le_add (div_le_div_of_nonneg_right hle ht.le)
    (mul_le_mul_of_nonneg_left hb (by positivity))).trans ?_)
  exact le_of_eq (by field_simp; ring)
end SM4
end
