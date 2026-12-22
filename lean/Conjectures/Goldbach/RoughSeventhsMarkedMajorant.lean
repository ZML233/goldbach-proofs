import Mathlib

noncomputable section
namespace Sevenths
def r : ℝ := 499 / 500
def h := fun t : ℝ => (max (1 - t/2) 0)^2
def g := fun t : ℝ =>
      (94 * min 1 (7*t) + 212 * min 1 (7*t/2) + 255 * min 1 (7*t/3)
       + 200 * min 1 (7*t/4) + 1239 * min 1 (t/r)) / 2000
def u := fun t : ℝ => min 1 (max 0 (7*t))
def b := fun t : ℝ =>
      t * (1000 - 493*u t - 325*u (t-1/7) - 182*u (t-2/7)) / 1000
def c := fun t : ℝ =>
      (1000 - 202*u t - 205*u (t-1/7) - 304*u (t-2/7) - 289*u (t-3/7)) / 1000
def m := fun s t : ℝ =>
      if s < 3/7 then b s * (min 1 (t/(r-s/2)))^2 else 0
end Sevenths

end

namespace Sevenths

set_option maxHeartbeats 2000000 in
theorem pair (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 2) : x - x^2/4 ≤ (g x)^2 + b x := by
  rcases le_total x (1/7 : ℝ) with hi0|lo0
  · have e0 : min 1 (7*x) = 7*x := min_eq_right (by linarith)
    have e1 : min 1 (7*x/2) = 7*x/2 := min_eq_right (by linarith)
    have e2 : min 1 (7*x/3) = 7*x/3 := min_eq_right (by linarith)
    have e3 : min 1 (7*x/4) = 7*x/4 := min_eq_right (by linarith)
    have e4 : min 1 (x/r) = x/r := min_eq_right (by unfold r; rw [div_le_iff₀ (by norm_num : (0:ℝ) < 499/500)]; linarith)
    have f0 : u x = 7*x := by unfold u; rw [max_eq_right (by linarith), min_eq_right (by linarith)]
    have f1 : u (x-1/7) = 0 := by unfold u; rw [max_eq_left (by linarith), min_eq_right (by norm_num)]
    have f2 : u (x-2/7) = 0 := by unfold u; rw [max_eq_left (by linarith), min_eq_right (by norm_num)]
    simp only [g, b, e0, e1, e2, e3, e4, f0, f1, f2]
    norm_num [r, div_eq_mul_inv]
    linarith only [sq_nonneg (x - (0 : ℝ))]
  rcases le_total x (2/7 : ℝ) with hi1|lo1
  · have e0 : min 1 (7*x) = 1 := min_eq_left (by linarith)
    have e1 : min 1 (7*x/2) = 7*x/2 := min_eq_right (by linarith)
    have e2 : min 1 (7*x/3) = 7*x/3 := min_eq_right (by linarith)
    have e3 : min 1 (7*x/4) = 7*x/4 := min_eq_right (by linarith)
    have e4 : min 1 (x/r) = x/r := min_eq_right (by unfold r; rw [div_le_iff₀ (by norm_num : (0:ℝ) < 499/500)]; linarith)
    have f0 : u x = 1 := by unfold u; rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    have f1 : u (x-1/7) = 7*(x-1/7) := by unfold u; rw [max_eq_right (by linarith), min_eq_right (by linarith)]
    have f2 : u (x-2/7) = 0 := by unfold u; rw [max_eq_left (by linarith), min_eq_right (by norm_num)]
    simp only [g, b, e0, e1, e2, e3, e4, f0, f1, f2]
    norm_num [r, div_eq_mul_inv]
    linarith only [sq_nonneg (x - (15119988422/118527583969 : ℝ))]
  rcases le_total x (3/7 : ℝ) with hi2|lo2
  · have e0 : min 1 (7*x) = 1 := min_eq_left (by linarith)
    have e1 : min 1 (7*x/2) = 1 := min_eq_left (by linarith)
    have e2 : min 1 (7*x/3) = 7*x/3 := min_eq_right (by linarith)
    have e3 : min 1 (7*x/4) = 7*x/4 := min_eq_right (by linarith)
    have e4 : min 1 (x/r) = x/r := min_eq_right (by unfold r; rw [div_le_iff₀ (by norm_num : (0:ℝ) < 499/500)]; linarith)
    have f0 : u x = 1 := by unfold u; rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    have f1 : u (x-1/7) = 1 := by unfold u; rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    have f2 : u (x-2/7) = 7*(x-2/7) := by unfold u; rw [max_eq_right (by linarith), min_eq_right (by linarith)]
    simp only [g, b, e0, e1, e2, e3, e4, f0, f1, f2]
    norm_num [r, div_eq_mul_inv]
    linarith only [sq_nonneg (x - (11899071166/34098583405 : ℝ))]
  rcases le_total x (4/7 : ℝ) with hi3|lo3
  · have e0 : min 1 (7*x) = 1 := min_eq_left (by linarith)
    have e1 : min 1 (7*x/2) = 1 := min_eq_left (by linarith)
    have e2 : min 1 (7*x/3) = 1 := min_eq_left (by linarith)
    have e3 : min 1 (7*x/4) = 7*x/4 := min_eq_right (by linarith)
    have e4 : min 1 (x/r) = x/r := min_eq_right (by unfold r; rw [div_le_iff₀ (by norm_num : (0:ℝ) < 499/500)]; linarith)
    have f0 : u x = 1 := by unfold u; rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    have f1 : u (x-1/7) = 1 := by unfold u; rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    have f2 : u (x-2/7) = 1 := by unfold u; rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    simp only [g, b, e0, e1, e2, e3, e4, f0, f1, f2]
    norm_num [r, div_eq_mul_inv]
    linarith only [sq_nonneg (x - (3/7 : ℝ)), lo2]
  rcases le_total x (499/500 : ℝ) with hi4|lo4
  · have e0 : min 1 (7*x) = 1 := min_eq_left (by linarith)
    have e1 : min 1 (7*x/2) = 1 := min_eq_left (by linarith)
    have e2 : min 1 (7*x/3) = 1 := min_eq_left (by linarith)
    have e3 : min 1 (7*x/4) = 1 := min_eq_left (by linarith)
    have e4 : min 1 (x/r) = x/r := min_eq_right (by unfold r; rw [div_le_iff₀ (by norm_num : (0:ℝ) < 499/500)]; linarith)
    have f0 : u x = 1 := by unfold u; rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    have f1 : u (x-1/7) = 1 := by unfold u; rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    have f2 : u (x-2/7) = 1 := by unfold u; rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    simp only [g, b, e0, e1, e2, e3, e4, f0, f1, f2]
    norm_num [r, div_eq_mul_inv]
    linarith only [sq_nonneg (x - (525507379/1265562500 : ℝ))]
  have e0 : min 1 (7*x) = 1 := min_eq_left (by linarith)
  have e1 : min 1 (7*x/2) = 1 := min_eq_left (by linarith)
  have e2 : min 1 (7*x/3) = 1 := min_eq_left (by linarith)
  have e3 : min 1 (7*x/4) = 1 := min_eq_left (by linarith)
  have e4 : min 1 (x/r) = 1 := min_eq_left (by unfold r; rw [le_div_iff₀ (by norm_num : (0:ℝ) < 499/500)]; linarith)
  have f0 : u x = 1 := by unfold u; rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  have f1 : u (x-1/7) = 1 := by unfold u; rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  have f2 : u (x-2/7) = 1 := by unfold u; rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  simp only [g, b, e0, e1, e2, e3, e4, f0, f1, f2]
  norm_num [r, div_eq_mul_inv]
  linarith only [sq_nonneg (x - (2 : ℝ))]

end Sevenths

namespace Sevenths
lemma hlow (x : ℝ) (hx : x ≤ 2) : h x = (1-x/2)^2 := by
  unfold h; rw [max_eq_left (by linarith : 0 ≤ 1-x/2)]
lemma hhigh (x : ℝ) (hx : 2 ≤ x) : h x = 0 := by
  unfold h; rw [max_eq_right (by linarith : 1-x/2 ≤ 0)]; norm_num
lemma gone (x : ℝ) (hx : r ≤ x) : g x = 1 := by
  unfold g r
  unfold r at hx
  rw [min_eq_left (by linarith : 1 ≤ 7*x), min_eq_left (by linarith : 1 ≤ 7*x/2),
    min_eq_left (by linarith : 1 ≤ 7*x/3),min_eq_left (by linarith : 1 ≤ 7*x/4),
    min_eq_left (by linarith : 1 ≤ x/(499/500))]
  norm_num
lemma uone (x : ℝ) (hx : 1/7 ≤ x) : u x = 1 := by
  unfold u
  exact min_eq_left (le_trans (by linarith : 1 ≤ 7*x) (le_max_right _ _))
lemma large (x y : ℝ) (hx : 0 ≤ x) (hy : r ≤ y) :
    (g x + g y - g (x+y))^2 + m x y + m y x + x*y*c (x+y)/2 = (g x)^2 + b x := by
  have hs : r ≤ x+y := by linarith
  rw [gone y hy, gone _ hs]
  unfold r at hy
  have hc : c (x+y) = 0 := by
    unfold c
    rw [uone _ (by linarith : 1/7 ≤ x+y),uone _ (by linarith : 1/7 ≤ x+y-1/7),
      uone _ (by linarith : 1/7 ≤ x+y-2/7), uone _ (by linarith : 1/7 ≤ x+y-3/7)]
    norm_num
  have hm : m x y = b x := by
    unfold m
    split
    · have ht : 1 ≤ y/(r-x/2) := by
        unfold r
        rw [le_div_iff₀ (by linarith : 0 < 499/500-x/2)]
        linarith
      rw [min_eq_left ht]; ring
    · unfold b
      rw [uone x (by linarith),uone (x-1/7) (by linarith),uone (x-2/7) (by linarith)]
      ring
  rw [hc, hm, show m y x = 0 by unfold m; rw [if_neg (by linarith : ¬ y < 3/7)]]
  ring
lemma reduceThree (x y z : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hs : x+y+z=4)
    (pair : x - x^2/4 ≤ (g x)^2 + b x)
    (small : y ≤ r → x*y/2 ≤ (g x + g y - g (x+y))^2 + m x y + m y x + x*y*c (x+y)/2) :
    max (1 - h x - h y - h z + h (x+y) + h (x+z) + h (y+z)) 0 ≤
        (g x + g y - g (x+y))^2 + m x y + m y x + x*y*c (x+y)/2 := by
  rw [hhigh (x+z) (by linarith), hhigh (y+z) (by linarith), hlow x (by linarith)]
  rcases le_total y r with hy|hy
  · apply le_trans _ (small hy)
    unfold r at hy
    rw [hlow y (by linarith), hlow (x+y) (by linarith), hhigh z (by linarith)]
    have hy0 : 0 ≤ y := by linarith
    exact max_le (by linarith) (by positivity)
  · rw [large x y hx hy]
    apply le_trans _ pair
    have hmono : h (x+y) ≤ h y := by
      unfold h
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith) le_rfl) 2
    have hz : 0 ≤ h z := sq_nonneg _
    exact max_le (by linarith) (by nlinarith [show x ≤ 2 by linarith])
end Sevenths

namespace Sevenths

theorem m_lower (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hy' : y ≤ r) :
    b x * y^2 ≤ m x y := by
  have hB : 0 ≤ b x := by
    have hlu (z : ℝ) : u z ≤ 1 := min_le_left _ _
    unfold b
    apply div_nonneg _ (by norm_num)
    exact mul_nonneg hx (by linarith only [hlu x, hlu (x-1/7), hlu (x-2/7)])
  unfold m
  split
  next h =>
    apply mul_le_mul_of_nonneg_left _ hB
    apply pow_le_pow_left₀ hy
    apply le_min
    · exact hy'.trans (by unfold r; norm_num)
    · have hd : 0 < r - x/2 := by unfold r; linarith
      apply (le_div_iff₀ hd).mpr
      exact (mul_le_mul_of_nonneg_left (by unfold r; linarith : r - x/2 ≤ 1) hy).trans (mul_one _).le
  next h =>
    have h1 (z : ℝ) (hz : 1/7 ≤ z) : u z = 1 := by
      unfold u
      exact min_eq_left ((show 1 ≤ 7*z by linarith).trans (le_max_right _ _))
    rw [b, h1 x (by linarith), h1 (x-1/7) (by linarith), h1 (x-2/7) (by linarith)]
    norm_num
end Sevenths


namespace Sevenths

set_option maxHeartbeats 1200000 in
theorem form0 (x : ℝ) (hl : 0 ≤ x) (hh : x ≤ (1/7)) : g x = ((357931/199600)*x+0) ∧ b x = x * ((-(3451/1000))*x+1) ∧ c x = ((-(707/500))*x+1) := by
  unfold g b c u r
  simp only [max_eq_right (by linarith only [hl,hh] : 0 ≤ 7*x),
    max_eq_left (by linarith only [hl,hh] : 7*(x-1/7) ≤ 0),
    max_eq_left (by linarith only [hl,hh] : 7*(x-2/7) ≤ 0),
    max_eq_left (by linarith only [hl,hh] : 7*(x-3/7) ≤ 0),
    min_eq_right (by linarith only [hl,hh] : 7*x ≤ 1),
    min_eq_right (by linarith only [hl,hh] : 7*x/2 ≤ 1),
    min_eq_right (by linarith only [hl,hh] : 7*x/3 ≤ 1),
    min_eq_right (by linarith only [hl,hh] : 7*x/4 ≤ 1),
    min_eq_right (by linarith only [hl,hh] : x/(499/500) ≤ 1), min_eq_right (by norm_num : (0:ℝ) ≤ 1)]
  constructor
  · ring
  constructor <;> ring

set_option maxHeartbeats 1200000 in
theorem form1 (x : ℝ) (hl : (1/7) ≤ x) (hh : x ≤ (2/7)) : g x = ((1461313/998000)*x+(47/1000)) ∧ b x = x * ((-(91/40))*x+(104/125)) ∧ c x = ((-(287/200))*x+(1003/1000)) := by
  unfold g b c u r
  simp only [max_eq_right (by linarith only [hl,hh] : 0 ≤ 7*x),
    max_eq_right (by linarith only [hl,hh] : 0 ≤ 7*(x-1/7)),
    max_eq_left (by linarith only [hl,hh] : 7*(x-2/7) ≤ 0),
    max_eq_left (by linarith only [hl,hh] : 7*(x-3/7) ≤ 0),
    min_eq_left (by linarith only [hl,hh] : 1 ≤ 7*x),
    min_eq_right (by linarith only [hl,hh] : 7*(x-1/7) ≤ 1),
    min_eq_right (by linarith only [hl,hh] : 7*x/2 ≤ 1),
    min_eq_right (by linarith only [hl,hh] : 7*x/3 ≤ 1),
    min_eq_right (by linarith only [hl,hh] : 7*x/4 ≤ 1),
    min_eq_right (by linarith only [hl,hh] : x/(499/500) ≤ 1), min_eq_right (by norm_num : (0:ℝ) ≤ 1)]
  constructor
  · ring
  constructor <;> ring

set_option maxHeartbeats 1200000 in
theorem form2 (x : ℝ) (hl : (2/7) ≤ x) (hh : x ≤ (3/7)) : g x = ((218211/199600)*x+(153/1000)) ∧ b x = x * ((-(637/500))*x+(273/500)) ∧ c x = ((-(266/125))*x+(1201/1000)) := by
  unfold g b c u r
  simp only [max_eq_right (by linarith only [hl,hh] : 0 ≤ 7*x),
    max_eq_right (by linarith only [hl,hh] : 0 ≤ 7*(x-1/7)),
    max_eq_right (by linarith only [hl,hh] : 0 ≤ 7*(x-2/7)),
    max_eq_left (by linarith only [hl,hh] : 7*(x-3/7) ≤ 0),
    min_eq_left (by linarith only [hl,hh] : 1 ≤ 7*x),
    min_eq_left (by linarith only [hl,hh] : 1 ≤ 7*(x-1/7)),
    min_eq_right (by linarith only [hl,hh] : 7*(x-2/7) ≤ 1),
    min_eq_left (by linarith only [hl,hh] : 1 ≤ 7*x/2),
    min_eq_right (by linarith only [hl,hh] : 7*x/3 ≤ 1),
    min_eq_right (by linarith only [hl,hh] : 7*x/4 ≤ 1),
    min_eq_right (by linarith only [hl,hh] : x/(499/500) ≤ 1), min_eq_right (by norm_num : (0:ℝ) ≤ 1)]
  constructor
  · ring
  constructor <;> ring

set_option maxHeartbeats 1200000 in
theorem form3 (x : ℝ) (hl : (3/7) ≤ x) (hh : x ≤ (4/7)) : g x = ((15883/19960)*x+(561/2000)) ∧ b x = x * (0*x+0) ∧ c x = ((-(2023/1000))*x+(289/250)) := by
  unfold g b c u r
  simp only [max_eq_right (by linarith only [hl,hh] : 0 ≤ 7*x),
    max_eq_right (by linarith only [hl,hh] : 0 ≤ 7*(x-1/7)),
    max_eq_right (by linarith only [hl,hh] : 0 ≤ 7*(x-2/7)),
    max_eq_right (by linarith only [hl,hh] : 0 ≤ 7*(x-3/7)),
    min_eq_left (by linarith only [hl,hh] : 1 ≤ 7*x),
    min_eq_left (by linarith only [hl,hh] : 1 ≤ 7*(x-1/7)),
    min_eq_left (by linarith only [hl,hh] : 1 ≤ 7*(x-2/7)),
    min_eq_right (by linarith only [hl,hh] : 7*(x-3/7) ≤ 1),
    min_eq_left (by linarith only [hl,hh] : 1 ≤ 7*x/2),
    min_eq_left (by linarith only [hl,hh] : 1 ≤ 7*x/3),
    min_eq_right (by linarith only [hl,hh] : 7*x/4 ≤ 1),
    min_eq_right (by linarith only [hl,hh] : x/(499/500) ≤ 1), min_eq_right (by norm_num : (0:ℝ) ≤ 1)]
  constructor
  · ring
  constructor <;> ring

set_option maxHeartbeats 1200000 in
theorem form4 (x : ℝ) (hl : (4/7) ≤ x) (hh : x ≤ (499/500)) : g x = ((1239/1996)*x+(761/2000)) ∧ b x = x * (0*x+0) ∧ c x = (0*x+0) := by
  unfold g b c u r
  simp only [max_eq_right (by linarith only [hl,hh] : 0 ≤ 7*x),
    max_eq_right (by linarith only [hl,hh] : 0 ≤ 7*(x-1/7)),
    max_eq_right (by linarith only [hl,hh] : 0 ≤ 7*(x-2/7)),
    max_eq_right (by linarith only [hl,hh] : 0 ≤ 7*(x-3/7)),
    min_eq_left (by linarith only [hl,hh] : 1 ≤ 7*x),
    min_eq_left (by linarith only [hl,hh] : 1 ≤ 7*(x-1/7)),
    min_eq_left (by linarith only [hl,hh] : 1 ≤ 7*(x-2/7)),
    min_eq_left (by linarith only [hl,hh] : 1 ≤ 7*(x-3/7)),
    min_eq_left (by linarith only [hl,hh] : 1 ≤ 7*x/2),
    min_eq_left (by linarith only [hl,hh] : 1 ≤ 7*x/3),
    min_eq_left (by linarith only [hl,hh] : 1 ≤ 7*x/4),
    min_eq_right (by linarith only [hl,hh] : x/(499/500) ≤ 1), min_eq_right (by norm_num : (0:ℝ) ≤ 1)]
  constructor
  · ring
  constructor <;> ring

set_option maxHeartbeats 1200000 in
theorem form5 (x : ℝ) (hl : (499/500) ≤ x) (hh : x ≤ (499/250)) : g x = (0*x+1) ∧ b x = x * (0*x+0) ∧ c x = (0*x+0) := by
  unfold g b c u r
  simp only [max_eq_right (by linarith only [hl,hh] : 0 ≤ 7*x),
    max_eq_right (by linarith only [hl,hh] : 0 ≤ 7*(x-1/7)),
    max_eq_right (by linarith only [hl,hh] : 0 ≤ 7*(x-2/7)),
    max_eq_right (by linarith only [hl,hh] : 0 ≤ 7*(x-3/7)),
    min_eq_left (by linarith only [hl,hh] : 1 ≤ 7*x),
    min_eq_left (by linarith only [hl,hh] : 1 ≤ 7*(x-1/7)),
    min_eq_left (by linarith only [hl,hh] : 1 ≤ 7*(x-2/7)),
    min_eq_left (by linarith only [hl,hh] : 1 ≤ 7*(x-3/7)),
    min_eq_left (by linarith only [hl,hh] : 1 ≤ 7*x/2),
    min_eq_left (by linarith only [hl,hh] : 1 ≤ 7*x/3),
    min_eq_left (by linarith only [hl,hh] : 1 ≤ 7*x/4),
    min_eq_left (by linarith only [hl,hh] : 1 ≤ x/(499/500)), min_eq_right (by norm_num : (0:ℝ) ≤ 1)]
  constructor
  · ring
  constructor <;> ring

end Sevenths

namespace Sevenths
set_option maxHeartbeats 2400000 in
theorem cert0 (x y : ℝ) (h0 : 0 ≤ (1*x+(-1)*y+0)) (h1 : 0 ≤ (0*x+1*y+0)) (h2 : 0 ≤ ((-7)*x+(-7)*y+1)) :
    0 ≤ (((357931/199600)*x+0) + ((357931/199600)*y+0) - ((357931/199600)*(x+y)+0))^2 + x * ((-(3451/1000))*x+1) * y^2 + y * ((-(3451/1000))*y+1) * x^2 + x*y*((-(707/500))*(x+y)+1)/2 - x*y/2 := by
  have e : (((357931/199600)*x+0) + ((357931/199600)*y+0) - ((357931/199600)*(x+y)+0))^2 + x * ((-(3451/1000))*x+1) * y^2 + y * ((-(3451/1000))*y+1) * x^2 + x*y*((-(707/500))*(x+y)+1)/2 - x*y/2 =
      (2051/1000) * (1*x+(-1)*y+0)^3 * (0*x+1*y+0)^1 +
      (3353/1000) * (1*x+(-1)*y+0)^2 * (0*x+1*y+0)^2 +
      (293/1000) * (1*x+(-1)*y+0)^2 * (0*x+1*y+0)^1 * ((-7)*x+(-7)*y+1)^1 +
      (651/250) * (1*x+(-1)*y+0)^1 * (0*x+1*y+0)^3 +
      (879/1000) * (1*x+(-1)*y+0)^1 * (0*x+1*y+0)^2 * ((-7)*x+(-7)*y+1)^1 +
      (651/500) * (0*x+1*y+0)^4 +
      (293/500) * (0*x+1*y+0)^3 * ((-7)*x+(-7)*y+1)^1 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert1 (x y : ℝ) (h0 : 0 ≤ (1*x+0*y+0)) (h1 : 0 ≤ ((-1)*x+1*y+0)) (h2 : 0 ≤ ((-7)*x+(-7)*y+1)) :
    0 ≤ (((357931/199600)*x+0) + ((357931/199600)*y+0) - ((357931/199600)*(x+y)+0))^2 + x * ((-(3451/1000))*x+1) * y^2 + y * ((-(3451/1000))*y+1) * x^2 + x*y*((-(707/500))*(x+y)+1)/2 - x*y/2 := by
  have e : (((357931/199600)*x+0) + ((357931/199600)*y+0) - ((357931/199600)*(x+y)+0))^2 + x * ((-(3451/1000))*x+1) * y^2 + y * ((-(3451/1000))*y+1) * x^2 + x*y*((-(707/500))*(x+y)+1)/2 - x*y/2 =
      (651/500) * (1*x+0*y+0)^4 +
      (651/250) * (1*x+0*y+0)^3 * ((-1)*x+1*y+0)^1 +
      (293/500) * (1*x+0*y+0)^3 * ((-7)*x+(-7)*y+1)^1 +
      (3353/1000) * (1*x+0*y+0)^2 * ((-1)*x+1*y+0)^2 +
      (879/1000) * (1*x+0*y+0)^2 * ((-1)*x+1*y+0)^1 * ((-7)*x+(-7)*y+1)^1 +
      (2051/1000) * (1*x+0*y+0)^1 * ((-1)*x+1*y+0)^3 +
      (293/1000) * (1*x+0*y+0)^1 * ((-1)*x+1*y+0)^2 * ((-7)*x+(-7)*y+1)^1 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert2 (x y : ℝ) (h0 : 0 ≤ ((-1)*x+1*y+0)) (h1 : 0 ≤ (0*x+(-7)*y+1)) (h2 : 0 ≤ (7*x+7*y+(-1))) :
    0 ≤ (((357931/199600)*x+0) + ((357931/199600)*y+0) - ((1461313/998000)*(x+y)+(47/1000)))^2 + x * ((-(3451/1000))*x+1) * y^2 + y * ((-(3451/1000))*y+1) * x^2 + x*y*((-(287/200))*(x+y)+(1003/1000))/2 - x*y/2 := by
  have e : (((357931/199600)*x+0) + ((357931/199600)*y+0) - ((1461313/998000)*(x+y)+(47/1000)))^2 + x * ((-(3451/1000))*x+1) * y^2 + y * ((-(3451/1000))*y+1) * x^2 + x*y*((-(287/200))*(x+y)+(1003/1000))/2 - x*y/2 =
      (293/1000) * ((-1)*x+1*y+0)^3 * (0*x+(-7)*y+1)^1 +
      (293/1000) * ((-1)*x+1*y+0)^3 * (7*x+7*y+(-1))^1 +
      (479/7000) * ((-1)*x+1*y+0)^2 * (0*x+(-7)*y+1)^2 +
      (187/2000) * ((-1)*x+1*y+0)^2 * (0*x+(-7)*y+1)^1 * (7*x+7*y+(-1))^1 +
      (933187/7000000) * ((-1)*x+1*y+0)^2 * (7*x+7*y+(-1))^2 +
      (93/12250) * ((-1)*x+1*y+0)^1 * (0*x+(-7)*y+1)^3 +
      (411/98000) * ((-1)*x+1*y+0)^1 * (0*x+(-7)*y+1)^2 * (7*x+7*y+(-1))^1 +
      (292031/6125000) * ((-1)*x+1*y+0)^1 * (0*x+(-7)*y+1)^1 * (7*x+7*y+(-1))^2 +
      (493687/24500000) * ((-1)*x+1*y+0)^1 * (7*x+7*y+(-1))^3 +
      (93/171500) * (0*x+(-7)*y+1)^4 +
      (137/343000) * (0*x+(-7)*y+1)^3 * (7*x+7*y+(-1))^1 +
      (292031/42875000) * (0*x+(-7)*y+1)^2 * (7*x+7*y+(-1))^2 +
      (493687/85750000) * (0*x+(-7)*y+1)^1 * (7*x+7*y+(-1))^3 +
      (347187/343000000) * (7*x+7*y+(-1))^4 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert3 (x y : ℝ) (h0 : 0 ≤ ((-7)*x+0*y+1)) (h1 : 0 ≤ (1*x+(-1)*y+0)) (h2 : 0 ≤ (7*x+7*y+(-1))) :
    0 ≤ (((357931/199600)*x+0) + ((357931/199600)*y+0) - ((1461313/998000)*(x+y)+(47/1000)))^2 + x * ((-(3451/1000))*x+1) * y^2 + y * ((-(3451/1000))*y+1) * x^2 + x*y*((-(287/200))*(x+y)+(1003/1000))/2 - x*y/2 := by
  have e : (((357931/199600)*x+0) + ((357931/199600)*y+0) - ((1461313/998000)*(x+y)+(47/1000)))^2 + x * ((-(3451/1000))*x+1) * y^2 + y * ((-(3451/1000))*y+1) * x^2 + x*y*((-(287/200))*(x+y)+(1003/1000))/2 - x*y/2 =
      (93/171500) * ((-7)*x+0*y+1)^4 +
      (93/12250) * ((-7)*x+0*y+1)^3 * (1*x+(-1)*y+0)^1 +
      (137/343000) * ((-7)*x+0*y+1)^3 * (7*x+7*y+(-1))^1 +
      (479/7000) * ((-7)*x+0*y+1)^2 * (1*x+(-1)*y+0)^2 +
      (411/98000) * ((-7)*x+0*y+1)^2 * (1*x+(-1)*y+0)^1 * (7*x+7*y+(-1))^1 +
      (292031/42875000) * ((-7)*x+0*y+1)^2 * (7*x+7*y+(-1))^2 +
      (293/1000) * ((-7)*x+0*y+1)^1 * (1*x+(-1)*y+0)^3 +
      (187/2000) * ((-7)*x+0*y+1)^1 * (1*x+(-1)*y+0)^2 * (7*x+7*y+(-1))^1 +
      (292031/6125000) * ((-7)*x+0*y+1)^1 * (1*x+(-1)*y+0)^1 * (7*x+7*y+(-1))^2 +
      (493687/85750000) * ((-7)*x+0*y+1)^1 * (7*x+7*y+(-1))^3 +
      (293/1000) * (1*x+(-1)*y+0)^3 * (7*x+7*y+(-1))^1 +
      (933187/7000000) * (1*x+(-1)*y+0)^2 * (7*x+7*y+(-1))^2 +
      (493687/24500000) * (1*x+(-1)*y+0)^1 * (7*x+7*y+(-1))^3 +
      (347187/343000000) * (7*x+7*y+(-1))^4 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert4 (x y : ℝ) (h0 : 0 ≤ ((-7)*x+(-7)*y+2)) (h1 : 0 ≤ (1*x+0*y+0)) (h2 : 0 ≤ (0*x+7*y+(-1))) :
    0 ≤ (((357931/199600)*x+0) + ((1461313/998000)*y+(47/1000)) - ((1461313/998000)*(x+y)+(47/1000)))^2 + x * ((-(3451/1000))*x+1) * y^2 + y * ((-(91/40))*y+(104/125)) * x^2 + x*y*((-(287/200))*(x+y)+(1003/1000))/2 - x*y/2 := by
  have e : (((357931/199600)*x+0) + ((1461313/998000)*y+(47/1000)) - ((1461313/998000)*(x+y)+(47/1000)))^2 + x * ((-(3451/1000))*x+1) * y^2 + y * ((-(91/40))*y+(104/125)) * x^2 + x*y*((-(287/200))*(x+y)+(1003/1000))/2 - x*y/2 =
      (293/49000) * ((-7)*x+(-7)*y+2)^3 * (1*x+0*y+0)^1 +
      (933187/7000000) * ((-7)*x+(-7)*y+2)^2 * (1*x+0*y+0)^2 +
      (2909/98000) * ((-7)*x+(-7)*y+2)^2 * (1*x+0*y+0)^1 * (0*x+7*y+(-1))^1 +
      (493687/500000) * ((-7)*x+(-7)*y+2)^1 * (1*x+0*y+0)^3 +
      (747937/3500000) * ((-7)*x+(-7)*y+2)^1 * (1*x+0*y+0)^2 * (0*x+7*y+(-1))^1 +
      (37/784) * ((-7)*x+(-7)*y+2)^1 * (1*x+0*y+0)^1 * (0*x+7*y+(-1))^2 +
      (2430309/1000000) * (1*x+0*y+0)^4 +
      (20687/500000) * (1*x+0*y+0)^3 * (0*x+7*y+(-1))^1 +
      (27187/7000000) * (1*x+0*y+0)^2 * (0*x+7*y+(-1))^2 +
      (1151/49000) * (1*x+0*y+0)^1 * (0*x+7*y+(-1))^3 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert5 (x y : ℝ) (h0 : 0 ≤ (0*x+(-7)*y+2)) (h1 : 0 ≤ (7*x+7*y+(-2))) (h2 : 0 ≤ ((-7)*x+0*y+1)) :
    0 ≤ (((357931/199600)*x+0) + ((1461313/998000)*y+(47/1000)) - ((218211/199600)*(x+y)+(153/1000)))^2 + x * ((-(3451/1000))*x+1) * y^2 + y * ((-(91/40))*y+(104/125)) * x^2 + x*y*((-(266/125))*(x+y)+(1201/1000))/2 - x*y/2 := by
  have e : (((357931/199600)*x+0) + ((1461313/998000)*y+(47/1000)) - ((218211/199600)*(x+y)+(153/1000)))^2 + x * ((-(3451/1000))*x+1) * y^2 + y * ((-(91/40))*y+(104/125)) * x^2 + x*y*((-(266/125))*(x+y)+(1201/1000))/2 - x*y/2 =
      (347187/343000000) * (0*x+(-7)*y+2)^4 +
      (902537/171500000) * (0*x+(-7)*y+2)^3 * (7*x+7*y+(-2))^1 +
      (20687/171500000) * (0*x+(-7)*y+2)^3 * ((-7)*x+0*y+1)^1 +
      (3413587/343000000) * (0*x+(-7)*y+2)^2 * (7*x+7*y+(-2))^2 +
      (530387/171500000) * (0*x+(-7)*y+2)^2 * (7*x+7*y+(-2))^1 * ((-7)*x+0*y+1)^1 +
      (27187/343000000) * (0*x+(-7)*y+2)^2 * ((-7)*x+0*y+1)^2 +
      (4001/490000) * (0*x+(-7)*y+2)^1 * (7*x+7*y+(-2))^3 +
      (9651/857500) * (0*x+(-7)*y+2)^1 * (7*x+7*y+(-2))^2 * ((-7)*x+0*y+1)^1 +
      (22107/3430000) * (0*x+(-7)*y+2)^1 * (7*x+7*y+(-2))^1 * ((-7)*x+0*y+1)^2 +
      (1151/343000) * (0*x+(-7)*y+2)^1 * ((-7)*x+0*y+1)^3 +
      (169/68600) * (7*x+7*y+(-2))^4 +
      (2841/343000) * (7*x+7*y+(-2))^3 * ((-7)*x+0*y+1)^1 +
      (3147/343000) * (7*x+7*y+(-2))^2 * ((-7)*x+0*y+1)^2 +
      (1151/343000) * (7*x+7*y+(-2))^1 * ((-7)*x+0*y+1)^3 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert6 (x y : ℝ) (h0 : 0 ≤ ((-7)*x+(-7)*y+3)) (h1 : 0 ≤ (1*x+0*y+0)) (h2 : 0 ≤ (0*x+7*y+(-2))) :
    0 ≤ (((357931/199600)*x+0) + ((218211/199600)*y+(153/1000)) - ((218211/199600)*(x+y)+(153/1000)))^2 + x * ((-(3451/1000))*x+1) * y^2 + y * ((-(637/500))*y+(273/500)) * x^2 + x*y*((-(266/125))*(x+y)+(1201/1000))/2 - x*y/2 := by
  have e : (((357931/199600)*x+0) + ((218211/199600)*y+(153/1000)) - ((218211/199600)*(x+y)+(153/1000)))^2 + x * ((-(3451/1000))*x+1) * y^2 + y * ((-(637/500))*y+(273/500)) * x^2 + x*y*((-(266/125))*(x+y)+(1201/1000))/2 - x*y/2 =
      (1151/49000) * ((-7)*x+(-7)*y+3)^3 * (1*x+0*y+0)^1 +
      (3147/7000) * ((-7)*x+(-7)*y+3)^2 * (1*x+0*y+0)^2 +
      (7801/98000) * ((-7)*x+(-7)*y+3)^2 * (1*x+0*y+0)^1 * (0*x+7*y+(-2))^1 +
      (2841/1000) * ((-7)*x+(-7)*y+3)^1 * (1*x+0*y+0)^3 +
      (3971/7000) * ((-7)*x+(-7)*y+3)^1 * (1*x+0*y+0)^2 * (0*x+7*y+(-2))^1 +
      (153/1750) * ((-7)*x+(-7)*y+3)^1 * (1*x+0*y+0)^1 * (0*x+7*y+(-2))^2 +
      (1183/200) * (1*x+0*y+0)^4 +
      (141/2000) * (1*x+0*y+0)^3 * (0*x+7*y+(-2))^1 +
      (17/1400) * (1*x+0*y+0)^2 * (0*x+7*y+(-2))^2 +
      (3069/98000) * (1*x+0*y+0)^1 * (0*x+7*y+(-2))^3 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert7 (x y : ℝ) (h0 : 0 ≤ (0*x+(-7)*y+3)) (h1 : 0 ≤ (7*x+7*y+(-3))) (h2 : 0 ≤ ((-7)*x+0*y+1)) :
    0 ≤ (((357931/199600)*x+0) + ((218211/199600)*y+(153/1000)) - ((15883/19960)*(x+y)+(561/2000)))^2 + x * ((-(3451/1000))*x+1) * y^2 + y * ((-(637/500))*y+(273/500)) * x^2 + x*y*((-(2023/1000))*(x+y)+(289/250))/2 - x*y/2 := by
  have e : (((357931/199600)*x+0) + ((218211/199600)*y+(153/1000)) - ((15883/19960)*(x+y)+(561/2000)))^2 + x * ((-(3451/1000))*x+1) * y^2 + y * ((-(637/500))*y+(273/500)) * x^2 + x*y*((-(2023/1000))*(x+y)+(289/250))/2 - x*y/2 =
      (169/68600) * (0*x+(-7)*y+3)^4 +
      (363/34300) * (0*x+(-7)*y+3)^3 * (7*x+7*y+(-3))^1 +
      (141/686000) * (0*x+(-7)*y+3)^3 * ((-7)*x+0*y+1)^1 +
      (920487/54880000) * (0*x+(-7)*y+3)^2 * (7*x+7*y+(-3))^2 +
      (313/42875) * (0*x+(-7)*y+3)^2 * (7*x+7*y+(-3))^1 * ((-7)*x+0*y+1)^1 +
      (17/68600) * (0*x+(-7)*y+3)^2 * ((-7)*x+0*y+1)^2 +
      (319687/27440000) * (0*x+(-7)*y+3)^1 * (7*x+7*y+(-3))^3 +
      (481927/27440000) * (0*x+(-7)*y+3)^1 * (7*x+7*y+(-3))^2 * ((-7)*x+0*y+1)^1 +
      (57/5488) * (0*x+(-7)*y+3)^1 * (7*x+7*y+(-3))^1 * ((-7)*x+0*y+1)^2 +
      (3069/686000) * (0*x+(-7)*y+3)^1 * ((-7)*x+0*y+1)^3 +
      (164487/54880000) * (7*x+7*y+(-3))^4 +
      (287247/27440000) * (7*x+7*y+(-3))^3 * ((-7)*x+0*y+1)^1 +
      (655527/54880000) * (7*x+7*y+(-3))^2 * ((-7)*x+0*y+1)^2 +
      (3069/686000) * (7*x+7*y+(-3))^1 * ((-7)*x+0*y+1)^3 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert8 (x y : ℝ) (h0 : 0 ≤ ((-7)*x+(-7)*y+4)) (h1 : 0 ≤ (1*x+0*y+0)) (h2 : 0 ≤ (0*x+7*y+(-3))) :
    0 ≤ (((357931/199600)*x+0) + ((15883/19960)*y+(561/2000)) - ((15883/19960)*(x+y)+(561/2000)))^2 + x * ((-(3451/1000))*x+1) * y^2 + y * (0*y+0) * x^2 + x*y*((-(2023/1000))*(x+y)+(289/250))/2 - x*y/2 := by
  have e : (((357931/199600)*x+0) + ((15883/19960)*y+(561/2000)) - ((15883/19960)*(x+y)+(561/2000)))^2 + x * ((-(3451/1000))*x+1) * y^2 + y * (0*y+0) * x^2 + x*y*((-(2023/1000))*(x+y)+(289/250))/2 - x*y/2 =
      (3069/98000) * ((-7)*x+(-7)*y+4)^3 * (1*x+0*y+0)^1 +
      (655527/1120000) * ((-7)*x+(-7)*y+4)^2 * (1*x+0*y+0)^2 +
      (10161/98000) * ((-7)*x+(-7)*y+4)^2 * (1*x+0*y+0)^1 * (0*x+7*y+(-3))^1 +
      (287247/80000) * ((-7)*x+(-7)*y+4)^1 * (1*x+0*y+0)^3 +
      (414287/560000) * ((-7)*x+(-7)*y+4)^1 * (1*x+0*y+0)^2 * (0*x+7*y+(-3))^1 +
      (2773/24500) * ((-7)*x+(-7)*y+4)^1 * (1*x+0*y+0)^1 * (0*x+7*y+(-3))^2 +
      (1151409/160000) * (1*x+0*y+0)^4 +
      (7847/80000) * (1*x+0*y+0)^3 * (0*x+7*y+(-3))^1 +
      (92327/1120000) * (1*x+0*y+0)^2 * (0*x+7*y+(-3))^2 +
      (2/49) * (1*x+0*y+0)^1 * (0*x+7*y+(-3))^3 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert9 (x y : ℝ) (h0 : 0 ≤ (0*x+(-7)*y+4)) (h1 : 0 ≤ (7*x+7*y+(-4))) (h2 : 0 ≤ ((-7)*x+0*y+1)) :
    0 ≤ (((357931/199600)*x+0) + ((15883/19960)*y+(561/2000)) - ((1239/1996)*(x+y)+(761/2000)))^2 + x * ((-(3451/1000))*x+1) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 := by
  have e : (((357931/199600)*x+0) + ((15883/19960)*y+(561/2000)) - ((1239/1996)*(x+y)+(761/2000)))^2 + x * ((-(3451/1000))*x+1) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 =
      (164487/54880000) * (0*x+(-7)*y+4)^4 +
      (2489/140000) * (0*x+(-7)*y+4)^3 * (7*x+7*y+(-4))^1 +
      (1121/3920000) * (0*x+(-7)*y+4)^3 * ((-7)*x+0*y+1)^1 +
      (1027781/27440000) * (0*x+(-7)*y+4)^2 * (7*x+7*y+(-4))^2 +
      (659041/27440000) * (0*x+(-7)*y+4)^2 * (7*x+7*y+(-4))^1 * ((-7)*x+0*y+1)^1 +
      (92327/54880000) * (0*x+(-7)*y+4)^2 * ((-7)*x+0*y+1)^2 +
      (4699/140000) * (0*x+(-7)*y+4)^1 * (7*x+7*y+(-4))^3 +
      (201263/3920000) * (0*x+(-7)*y+4)^1 * (7*x+7*y+(-4))^2 * ((-7)*x+0*y+1)^1 +
      (647837/27440000) * (0*x+(-7)*y+4)^1 * (7*x+7*y+(-4))^1 * ((-7)*x+0*y+1)^2 +
      (2/343) * (0*x+(-7)*y+4)^1 * ((-7)*x+0*y+1)^3 +
      (597647/54880000) * (7*x+7*y+(-4))^4 +
      (757647/27440000) * (7*x+7*y+(-4))^3 * ((-7)*x+0*y+1)^1 +
      (1237647/54880000) * (7*x+7*y+(-4))^2 * ((-7)*x+0*y+1)^2 +
      (2/343) * (7*x+7*y+(-4))^1 * ((-7)*x+0*y+1)^3 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert10 (x y : ℝ) (h0 : 0 ≤ ((-7)*x+0*y+1)) (h1 : 0 ≤ (6951*x+(-3500)*y+2000)) (h2 : 0 ≤ (0*x+7*y+(-4))) :
    0 ≤ (((357931/199600)*x+0) + ((1239/1996)*y+(761/2000)) - ((1239/1996)*(x+y)+(761/2000)))^2 + x * ((-(3451/1000))*x+1) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 := by
  have e : (((357931/199600)*x+0) + ((1239/1996)*y+(761/2000)) - ((1239/1996)*(x+y)+(761/2000)))^2 + x * ((-(3451/1000))*x+1) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 =
      (2/340599) * ((-7)*x+0*y+1)^3 * (6951*x+(-3500)*y+2000)^1 +
      (1000/340599) * ((-7)*x+0*y+1)^3 * (0*x+7*y+(-4))^1 +
      (412549/18038123040000) * ((-7)*x+0*y+1)^2 * (6951*x+(-3500)*y+2000)^2 +
      (650869/18038123040) * ((-7)*x+0*y+1)^2 * (6951*x+(-3500)*y+2000)^1 * (0*x+7*y+(-4))^1 +
      (3175675/257687472) * ((-7)*x+0*y+1)^2 * (0*x+7*y+(-4))^2 +
      (28061/995103121040000) * ((-7)*x+0*y+1)^1 * (6951*x+(-3500)*y+2000)^3 +
      (25635319/447796404468000) * ((-7)*x+0*y+1)^1 * (6951*x+(-3500)*y+2000)^2 * (0*x+7*y+(-4))^1 +
      (34958927/895592808936) * ((-7)*x+0*y+1)^1 * (6951*x+(-3500)*y+2000)^1 * (0*x+7*y+(-4))^2 +
      (1954666625/223898202234) * ((-7)*x+0*y+1)^1 * (0*x+7*y+(-4))^3 +
      (597647/53359419556406880000) * (6951*x+(-3500)*y+2000)^4 +
      (16045391/666992744455086000) * (6951*x+(-3500)*y+2000)^3 * (0*x+7*y+(-4))^1 +
      (577585789/27791364352295250) * (6951*x+(-3500)*y+2000)^2 * (0*x+7*y+(-4))^2 +
      (2781654718/333496372227543) * (6951*x+(-3500)*y+2000)^1 * (0*x+7*y+(-4))^3 +
      (427451070125/333496372227543) * (0*x+7*y+(-4))^4 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert11 (x y : ℝ) (h0 : 0 ≤ ((-500)*x+(-500)*y+499)) (h1 : 0 ≤ (1*x+0*y+0)) (h2 : 0 ≤ ((-6951)*x+3500*y+(-2000))) :
    0 ≤ (((357931/199600)*x+0) + ((1239/1996)*y+(761/2000)) - ((1239/1996)*(x+y)+(761/2000)))^2 + x * ((-(3451/1000))*x+1) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 := by
  have e : (((357931/199600)*x+0) + ((1239/1996)*y+(761/2000)) - ((1239/1996)*(x+y)+(761/2000)))^2 + x * ((-(3451/1000))*x+1) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 =
      (14/3327970157) * ((-500)*x+(-500)*y+499)^3 * (1*x+0*y+0)^1 +
      (18672969/356647840000) * ((-500)*x+(-500)*y+499)^2 * (1*x+0*y+0)^2 +
      (19437/3327970157000) * ((-500)*x+(-500)*y+499)^2 * (1*x+0*y+0)^1 * ((-6951)*x+3500*y+(-2000))^1 +
      (328383993/2986000000) * ((-500)*x+(-500)*y+499)^1 * (1*x+0*y+0)^3 +
      (120604391/4458098000000) * ((-500)*x+(-500)*y+499)^1 * (1*x+0*y+0)^2 * ((-6951)*x+3500*y+(-2000))^1 +
      (1492507/831992539250000) * ((-500)*x+(-500)*y+499)^1 * (1*x+0*y+0)^1 * ((-6951)*x+3500*y+(-2000))^2 +
      (23937259927/500000000) * (1*x+0*y+0)^4 +
      (7782358561/373250000000) * (1*x+0*y+0)^3 * ((-6951)*x+3500*y+(-2000))^1 +
      (3439315223/1114524500000000) * (1*x+0*y+0)^2 * ((-6951)*x+3500*y+(-2000))^2 +
      (124251/831992539250000) * (1*x+0*y+0)^1 * ((-6951)*x+3500*y+(-2000))^3 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert12 (x y : ℝ) (h0 : 0 ≤ (0*x+(-500)*y+499)) (h1 : 0 ≤ (500*x+500*y+(-499))) (h2 : 0 ≤ ((-7)*x+0*y+1)) :
    0 ≤ (((357931/199600)*x+0) + ((1239/1996)*y+(761/2000)) - (0*(x+y)+1))^2 + x * ((-(3451/1000))*x+1) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 := by
  have e : (((357931/199600)*x+0) + ((1239/1996)*y+(761/2000)) - (0*(x+y)+1))^2 + x * ((-(3451/1000))*x+1) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 =
      (23937259927/31250000000000000000) * (0*x+(-500)*y+499)^4 +
      (17515711343823/3898437500000000000000) * (0*x+(-500)*y+499)^3 * (500*x+500*y+(-499))^1 +
      (7782358561/31250000000000000) * (0*x+(-500)*y+499)^3 * ((-7)*x+0*y+1)^1 +
      (35957087939032281/3890640625000000000000000) * (0*x+(-500)*y+499)^2 * (500*x+500*y+(-499))^2 +
      (15696425439817/15593750000000000000) * (0*x+(-500)*y+499)^2 * (500*x+500*y+(-499))^1 * ((-7)*x+0*y+1)^1 +
      (3439315223/125000000000000) * (0*x+(-500)*y+499)^2 * ((-7)*x+0*y+1)^2 +
      (15696469716412177/1945320312500000000000000) * (0*x+(-500)*y+499)^1 * (500*x+500*y+(-499))^3 +
      (10249645365544683/7781281250000000000000) * (0*x+(-500)*y+499)^1 * (500*x+500*y+(-499))^2 * ((-7)*x+0*y+1)^1 +
      (2084435233777/31187500000000000) * (0*x+(-500)*y+499)^1 * (500*x+500*y+(-499))^1 * ((-7)*x+0*y+1)^2 +
      (124251/125000000) * (0*x+(-500)*y+499)^1 * ((-7)*x+0*y+1)^3 +
      (19872661170771927/7781281250000000000000000) * (500*x+500*y+(-499))^4 +
      (4354944135123561/7781281250000000000000) * (500*x+500*y+(-499))^3 * ((-7)*x+0*y+1)^1 +
      (1271845964717223/31125125000000000000) * (500*x+500*y+(-499))^2 * ((-7)*x+0*y+1)^2 +
      (124251/125000000) * (500*x+500*y+(-499))^1 * ((-7)*x+0*y+1)^3 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert13 (x y : ℝ) (h0 : 0 ≤ (1*x+(-1)*y+0)) (h1 : 0 ≤ (0*x+7*y+(-1))) (h2 : 0 ≤ ((-7)*x+(-7)*y+3)) :
    0 ≤ (((1461313/998000)*x+(47/1000)) + ((1461313/998000)*y+(47/1000)) - ((218211/199600)*(x+y)+(153/1000)))^2 + x * ((-(91/40))*x+(104/125)) * y^2 + y * ((-(91/40))*y+(104/125)) * x^2 + x*y*((-(266/125))*(x+y)+(1201/1000))/2 - x*y/2 := by
  have e : (((1461313/998000)*x+(47/1000)) + ((1461313/998000)*y+(47/1000)) - ((218211/199600)*(x+y)+(153/1000)))^2 + x * ((-(91/40))*x+(104/125)) * y^2 + y * ((-(91/40))*y+(104/125)) * x^2 + x*y*((-(266/125))*(x+y)+(1201/1000))/2 - x*y/2 =
      (1183/200) * (1*x+(-1)*y+0)^4 +
      (1667/400) * (1*x+(-1)*y+0)^3 * (0*x+7*y+(-1))^1 +
      (28007/10000) * (1*x+(-1)*y+0)^3 * ((-7)*x+(-7)*y+3)^1 +
      (381/400) * (1*x+(-1)*y+0)^2 * (0*x+7*y+(-1))^2 +
      (16439/8750) * (1*x+(-1)*y+0)^2 * (0*x+7*y+(-1))^1 * ((-7)*x+(-7)*y+3)^1 +
      (3413587/7000000) * (1*x+(-1)*y+0)^2 * ((-7)*x+(-7)*y+3)^2 +
      (5/49) * (1*x+(-1)*y+0)^1 * (0*x+7*y+(-1))^3 +
      (113247/245000) * (1*x+(-1)*y+0)^1 * (0*x+7*y+(-1))^2 * ((-7)*x+(-7)*y+3)^1 +
      (1574231/6125000) * (1*x+(-1)*y+0)^1 * (0*x+7*y+(-1))^1 * ((-7)*x+(-7)*y+3)^2 +
      (902537/24500000) * (1*x+(-1)*y+0)^1 * ((-7)*x+(-7)*y+3)^3 +
      (5/686) * (0*x+7*y+(-1))^4 +
      (37749/857500) * (0*x+7*y+(-1))^3 * ((-7)*x+(-7)*y+3)^1 +
      (1574231/42875000) * (0*x+7*y+(-1))^2 * ((-7)*x+(-7)*y+3)^2 +
      (902537/85750000) * (0*x+7*y+(-1))^1 * ((-7)*x+(-7)*y+3)^3 +
      (347187/343000000) * ((-7)*x+(-7)*y+3)^4 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert14 (x y : ℝ) (h0 : 0 ≤ (7*x+0*y+(-1))) (h1 : 0 ≤ ((-1)*x+1*y+0)) (h2 : 0 ≤ ((-7)*x+(-7)*y+3)) :
    0 ≤ (((1461313/998000)*x+(47/1000)) + ((1461313/998000)*y+(47/1000)) - ((218211/199600)*(x+y)+(153/1000)))^2 + x * ((-(91/40))*x+(104/125)) * y^2 + y * ((-(91/40))*y+(104/125)) * x^2 + x*y*((-(266/125))*(x+y)+(1201/1000))/2 - x*y/2 := by
  have e : (((1461313/998000)*x+(47/1000)) + ((1461313/998000)*y+(47/1000)) - ((218211/199600)*(x+y)+(153/1000)))^2 + x * ((-(91/40))*x+(104/125)) * y^2 + y * ((-(91/40))*y+(104/125)) * x^2 + x*y*((-(266/125))*(x+y)+(1201/1000))/2 - x*y/2 =
      (5/686) * (7*x+0*y+(-1))^4 +
      (5/49) * (7*x+0*y+(-1))^3 * ((-1)*x+1*y+0)^1 +
      (37749/857500) * (7*x+0*y+(-1))^3 * ((-7)*x+(-7)*y+3)^1 +
      (381/400) * (7*x+0*y+(-1))^2 * ((-1)*x+1*y+0)^2 +
      (113247/245000) * (7*x+0*y+(-1))^2 * ((-1)*x+1*y+0)^1 * ((-7)*x+(-7)*y+3)^1 +
      (1574231/42875000) * (7*x+0*y+(-1))^2 * ((-7)*x+(-7)*y+3)^2 +
      (1667/400) * (7*x+0*y+(-1))^1 * ((-1)*x+1*y+0)^3 +
      (16439/8750) * (7*x+0*y+(-1))^1 * ((-1)*x+1*y+0)^2 * ((-7)*x+(-7)*y+3)^1 +
      (1574231/6125000) * (7*x+0*y+(-1))^1 * ((-1)*x+1*y+0)^1 * ((-7)*x+(-7)*y+3)^2 +
      (902537/85750000) * (7*x+0*y+(-1))^1 * ((-7)*x+(-7)*y+3)^3 +
      (1183/200) * ((-1)*x+1*y+0)^4 +
      (28007/10000) * ((-1)*x+1*y+0)^3 * ((-7)*x+(-7)*y+3)^1 +
      (3413587/7000000) * ((-1)*x+1*y+0)^2 * ((-7)*x+(-7)*y+3)^2 +
      (902537/24500000) * ((-1)*x+1*y+0)^1 * ((-7)*x+(-7)*y+3)^3 +
      (347187/343000000) * ((-7)*x+(-7)*y+3)^4 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert15 (x y : ℝ) (h0 : 0 ≤ ((-1)*x+1*y+0)) (h1 : 0 ≤ (0*x+(-7)*y+2)) (h2 : 0 ≤ (7*x+7*y+(-3))) :
    0 ≤ (((1461313/998000)*x+(47/1000)) + ((1461313/998000)*y+(47/1000)) - ((15883/19960)*(x+y)+(561/2000)))^2 + x * ((-(91/40))*x+(104/125)) * y^2 + y * ((-(91/40))*y+(104/125)) * x^2 + x*y*((-(2023/1000))*(x+y)+(289/250))/2 - x*y/2 := by
  have e : (((1461313/998000)*x+(47/1000)) + ((1461313/998000)*y+(47/1000)) - ((15883/19960)*(x+y)+(561/2000)))^2 + x * ((-(91/40))*x+(104/125)) * y^2 + y * ((-(91/40))*y+(104/125)) * x^2 + x*y*((-(2023/1000))*(x+y)+(289/250))/2 - x*y/2 =
      (1183/200) * ((-1)*x+1*y+0)^4 +
      (1667/400) * ((-1)*x+1*y+0)^3 * (0*x+(-7)*y+2)^1 +
      (43873/10000) * ((-1)*x+1*y+0)^3 * (7*x+7*y+(-3))^1 +
      (381/400) * ((-1)*x+1*y+0)^2 * (0*x+(-7)*y+2)^2 +
      (183593/70000) * ((-1)*x+1*y+0)^2 * (0*x+(-7)*y+2)^1 * (7*x+7*y+(-3))^1 +
      (33044583/28000000) * ((-1)*x+1*y+0)^2 * (7*x+7*y+(-3))^2 +
      (5/49) * ((-1)*x+1*y+0)^1 * (0*x+(-7)*y+2)^3 +
      (287541/490000) * ((-1)*x+1*y+0)^1 * (0*x+(-7)*y+2)^2 * (7*x+7*y+(-3))^1 +
      (27672583/49000000) * ((-1)*x+1*y+0)^1 * (0*x+(-7)*y+2)^1 * (7*x+7*y+(-3))^2 +
      (13480783/98000000) * ((-1)*x+1*y+0)^1 * (7*x+7*y+(-3))^3 +
      (5/686) * (0*x+(-7)*y+2)^4 +
      (95847/1715000) * (0*x+(-7)*y+2)^3 * (7*x+7*y+(-3))^1 +
      (27672583/343000000) * (0*x+(-7)*y+2)^2 * (7*x+7*y+(-3))^2 +
      (13480783/343000000) * (0*x+(-7)*y+2)^1 * (7*x+7*y+(-3))^3 +
      (1155169/196000000) * (7*x+7*y+(-3))^4 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert16 (x y : ℝ) (h0 : 0 ≤ ((-7)*x+0*y+2)) (h1 : 0 ≤ (1*x+(-1)*y+0)) (h2 : 0 ≤ (7*x+7*y+(-3))) :
    0 ≤ (((1461313/998000)*x+(47/1000)) + ((1461313/998000)*y+(47/1000)) - ((15883/19960)*(x+y)+(561/2000)))^2 + x * ((-(91/40))*x+(104/125)) * y^2 + y * ((-(91/40))*y+(104/125)) * x^2 + x*y*((-(2023/1000))*(x+y)+(289/250))/2 - x*y/2 := by
  have e : (((1461313/998000)*x+(47/1000)) + ((1461313/998000)*y+(47/1000)) - ((15883/19960)*(x+y)+(561/2000)))^2 + x * ((-(91/40))*x+(104/125)) * y^2 + y * ((-(91/40))*y+(104/125)) * x^2 + x*y*((-(2023/1000))*(x+y)+(289/250))/2 - x*y/2 =
      (5/686) * ((-7)*x+0*y+2)^4 +
      (5/49) * ((-7)*x+0*y+2)^3 * (1*x+(-1)*y+0)^1 +
      (95847/1715000) * ((-7)*x+0*y+2)^3 * (7*x+7*y+(-3))^1 +
      (381/400) * ((-7)*x+0*y+2)^2 * (1*x+(-1)*y+0)^2 +
      (287541/490000) * ((-7)*x+0*y+2)^2 * (1*x+(-1)*y+0)^1 * (7*x+7*y+(-3))^1 +
      (27672583/343000000) * ((-7)*x+0*y+2)^2 * (7*x+7*y+(-3))^2 +
      (1667/400) * ((-7)*x+0*y+2)^1 * (1*x+(-1)*y+0)^3 +
      (183593/70000) * ((-7)*x+0*y+2)^1 * (1*x+(-1)*y+0)^2 * (7*x+7*y+(-3))^1 +
      (27672583/49000000) * ((-7)*x+0*y+2)^1 * (1*x+(-1)*y+0)^1 * (7*x+7*y+(-3))^2 +
      (13480783/343000000) * ((-7)*x+0*y+2)^1 * (7*x+7*y+(-3))^3 +
      (1183/200) * (1*x+(-1)*y+0)^4 +
      (43873/10000) * (1*x+(-1)*y+0)^3 * (7*x+7*y+(-3))^1 +
      (33044583/28000000) * (1*x+(-1)*y+0)^2 * (7*x+7*y+(-3))^2 +
      (13480783/98000000) * (1*x+(-1)*y+0)^1 * (7*x+7*y+(-3))^3 +
      (1155169/196000000) * (7*x+7*y+(-3))^4 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert17 (x y : ℝ) (h0 : 0 ≤ ((-7)*x+(-7)*y+4)) (h1 : 0 ≤ (7*x+0*y+(-1))) (h2 : 0 ≤ (0*x+7*y+(-2))) :
    0 ≤ (((1461313/998000)*x+(47/1000)) + ((218211/199600)*y+(153/1000)) - ((15883/19960)*(x+y)+(561/2000)))^2 + x * ((-(91/40))*x+(104/125)) * y^2 + y * ((-(637/500))*y+(273/500)) * x^2 + x*y*((-(2023/1000))*(x+y)+(289/250))/2 - x*y/2 := by
  have e : (((1461313/998000)*x+(47/1000)) + ((218211/199600)*y+(153/1000)) - ((15883/19960)*(x+y)+(561/2000)))^2 + x * ((-(91/40))*x+(104/125)) * y^2 + y * ((-(637/500))*y+(273/500)) * x^2 + x*y*((-(2023/1000))*(x+y)+(289/250))/2 - x*y/2 =
      (169/68600) * ((-7)*x+(-7)*y+4)^4 +
      (43873/3430000) * ((-7)*x+(-7)*y+4)^3 * (7*x+0*y+(-1))^1 +
      (363/34300) * ((-7)*x+(-7)*y+4)^3 * (0*x+7*y+(-2))^1 +
      (33044583/1372000000) * ((-7)*x+(-7)*y+4)^2 * (7*x+0*y+(-1))^2 +
      (4614881/137200000) * ((-7)*x+(-7)*y+4)^2 * (7*x+0*y+(-1))^1 * (0*x+7*y+(-2))^1 +
      (920487/54880000) * ((-7)*x+(-7)*y+4)^2 * (0*x+7*y+(-2))^2 +
      (13480783/686000000) * ((-7)*x+(-7)*y+4)^1 * (7*x+0*y+(-1))^3 +
      (20058793/686000000) * ((-7)*x+(-7)*y+4)^1 * (7*x+0*y+(-1))^2 * (0*x+7*y+(-2))^1 +
      (3434037/137200000) * ((-7)*x+(-7)*y+4)^1 * (7*x+0*y+(-1))^1 * (0*x+7*y+(-2))^2 +
      (319687/27440000) * ((-7)*x+(-7)*y+4)^1 * (0*x+7*y+(-2))^3 +
      (1155169/196000000) * (7*x+0*y+(-1))^4 +
      (1061097/171500000) * (7*x+0*y+(-1))^3 * (0*x+7*y+(-2))^1 +
      (227/98000000) * (7*x+0*y+(-1))^2 * (0*x+7*y+(-2))^2 +
      (143519/34300000) * (7*x+0*y+(-1))^1 * (0*x+7*y+(-2))^3 +
      (164487/54880000) * (0*x+7*y+(-2))^4 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert18 (x y : ℝ) (h0 : 0 ≤ (0*x+(-7)*y+3)) (h1 : 0 ≤ (7*x+7*y+(-4))) (h2 : 0 ≤ ((-7)*x+0*y+2)) :
    0 ≤ (((1461313/998000)*x+(47/1000)) + ((218211/199600)*y+(153/1000)) - ((1239/1996)*(x+y)+(761/2000)))^2 + x * ((-(91/40))*x+(104/125)) * y^2 + y * ((-(637/500))*y+(273/500)) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 := by
  have e : (((1461313/998000)*x+(47/1000)) + ((218211/199600)*y+(153/1000)) - ((1239/1996)*(x+y)+(761/2000)))^2 + x * ((-(91/40))*x+(104/125)) * y^2 + y * ((-(637/500))*y+(273/500)) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 =
      (1155169/196000000) * (0*x+(-7)*y+3)^4 +
      (3104803/98000000) * (0*x+(-7)*y+3)^3 * (7*x+7*y+(-4))^1 +
      (1061097/171500000) * (0*x+(-7)*y+3)^3 * ((-7)*x+0*y+2)^1 +
      (12382829/196000000) * (0*x+(-7)*y+3)^2 * (7*x+7*y+(-4))^2 +
      (35252599/686000000) * (0*x+(-7)*y+3)^2 * (7*x+7*y+(-4))^1 * ((-7)*x+0*y+2)^1 +
      (227/98000000) * (0*x+(-7)*y+3)^2 * ((-7)*x+0*y+2)^2 +
      (384197/7000000) * (0*x+(-7)*y+3)^1 * (7*x+7*y+(-4))^3 +
      (9279887/98000000) * (0*x+(-7)*y+3)^1 * (7*x+7*y+(-4))^2 * ((-7)*x+0*y+2)^1 +
      (30178283/686000000) * (0*x+(-7)*y+3)^1 * (7*x+7*y+(-4))^1 * ((-7)*x+0*y+2)^2 +
      (143519/34300000) * (0*x+(-7)*y+3)^1 * ((-7)*x+0*y+2)^3 +
      (857281/49000000) * (7*x+7*y+(-4))^4 +
      (16975499/343000000) * (7*x+7*y+(-4))^3 * ((-7)*x+0*y+2)^1 +
      (67904563/1372000000) * (7*x+7*y+(-4))^2 * ((-7)*x+0*y+2)^2 +
      (2811861/137200000) * (7*x+7*y+(-4))^1 * ((-7)*x+0*y+2)^3 +
      (164487/54880000) * ((-7)*x+0*y+2)^4 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert19 (x y : ℝ) (h0 : 0 ≤ ((-7)*x+0*y+2)) (h1 : 0 ≤ (7*x+(-7)*y+2)) (h2 : 0 ≤ (0*x+7*y+(-3))) :
    0 ≤ (((1461313/998000)*x+(47/1000)) + ((15883/19960)*y+(561/2000)) - ((1239/1996)*(x+y)+(761/2000)))^2 + x * ((-(91/40))*x+(104/125)) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 := by
  have e : (((1461313/998000)*x+(47/1000)) + ((15883/19960)*y+(561/2000)) - ((1239/1996)*(x+y)+(761/2000)))^2 + x * ((-(91/40))*x+(104/125)) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 =
      (164487/54880000) * ((-7)*x+0*y+2)^4 +
      (2811861/137200000) * ((-7)*x+0*y+2)^3 * (7*x+(-7)*y+2)^1 +
      (515173/19600000) * ((-7)*x+0*y+2)^3 * (0*x+7*y+(-3))^1 +
      (67904563/1372000000) * ((-7)*x+0*y+2)^2 * (7*x+(-7)*y+2)^2 +
      (79136963/686000000) * ((-7)*x+0*y+2)^2 * (7*x+(-7)*y+2)^1 * (0*x+7*y+(-3))^1 +
      (93254863/1372000000) * ((-7)*x+0*y+2)^2 * (0*x+7*y+(-3))^2 +
      (16975499/343000000) * ((-7)*x+0*y+2)^1 * (7*x+(-7)*y+2)^3 +
      (6781409/42875000) * ((-7)*x+0*y+2)^1 * (7*x+(-7)*y+2)^2 * (0*x+7*y+(-3))^1 +
      (59200797/343000000) * ((-7)*x+0*y+2)^1 * (7*x+(-7)*y+2)^1 * (0*x+7*y+(-3))^2 +
      (685157/10718750) * ((-7)*x+0*y+2)^1 * (0*x+7*y+(-3))^3 +
      (857281/49000000) * (7*x+(-7)*y+2)^4 +
      (1692737/24500000) * (7*x+(-7)*y+2)^3 * (0*x+7*y+(-3))^1 +
      (5095361/49000000) * (7*x+(-7)*y+2)^2 * (0*x+7*y+(-3))^2 +
      (54116/765625) * (7*x+(-7)*y+2)^1 * (0*x+7*y+(-3))^3 +
      (14004/765625) * (0*x+7*y+(-3))^4 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert20 (x y : ℝ) (h0 : 0 ≤ (0*x+(-7)*y+4)) (h1 : 0 ≤ (7*x+0*y+(-1))) (h2 : 0 ≤ ((-7)*x+7*y+(-2))) :
    0 ≤ (((1461313/998000)*x+(47/1000)) + ((15883/19960)*y+(561/2000)) - ((1239/1996)*(x+y)+(761/2000)))^2 + x * ((-(91/40))*x+(104/125)) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 := by
  have e : (((1461313/998000)*x+(47/1000)) + ((15883/19960)*y+(561/2000)) - ((1239/1996)*(x+y)+(761/2000)))^2 + x * ((-(91/40))*x+(104/125)) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 =
      (164487/54880000) * (0*x+(-7)*y+4)^4 +
      (515173/19600000) * (0*x+(-7)*y+4)^3 * (7*x+0*y+(-1))^1 +
      (2489/140000) * (0*x+(-7)*y+4)^3 * ((-7)*x+7*y+(-2))^1 +
      (93254863/1372000000) * (0*x+(-7)*y+4)^2 * (7*x+0*y+(-1))^2 +
      (13642213/137200000) * (0*x+(-7)*y+4)^2 * (7*x+0*y+(-1))^1 * ((-7)*x+7*y+(-2))^1 +
      (1027781/27440000) * (0*x+(-7)*y+4)^2 * ((-7)*x+7*y+(-2))^2 +
      (685157/10718750) * (0*x+(-7)*y+4)^1 * (7*x+0*y+(-1))^3 +
      (106403413/686000000) * (0*x+(-7)*y+4)^1 * (7*x+0*y+(-1))^2 * ((-7)*x+7*y+(-2))^1 +
      (2445099/19600000) * (0*x+(-7)*y+4)^1 * (7*x+0*y+(-1))^1 * ((-7)*x+7*y+(-2))^2 +
      (4699/140000) * (0*x+(-7)*y+4)^1 * ((-7)*x+7*y+(-2))^3 +
      (14004/765625) * (7*x+0*y+(-1))^4 +
      (711757/10718750) * (7*x+0*y+(-1))^3 * ((-7)*x+7*y+(-2))^1 +
      (121865463/1372000000) * (7*x+0*y+(-1))^2 * ((-7)*x+7*y+(-2))^2 +
      (7079691/137200000) * (7*x+0*y+(-1))^1 * ((-7)*x+7*y+(-2))^3 +
      (597647/54880000) * ((-7)*x+7*y+(-2))^4 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert21 (x y : ℝ) (h0 : 0 ≤ ((-7)*x+0*y+2)) (h1 : 0 ≤ (3451*x+(-3500)*y+1507)) (h2 : 0 ≤ (0*x+7*y+(-4))) :
    0 ≤ (((1461313/998000)*x+(47/1000)) + ((1239/1996)*y+(761/2000)) - ((1239/1996)*(x+y)+(761/2000)))^2 + x * ((-(91/40))*x+(104/125)) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 := by
  have e : (((1461313/998000)*x+(47/1000)) + ((1239/1996)*y+(761/2000)) - ((1239/1996)*(x+y)+(761/2000)))^2 + x * ((-(91/40))*x+(104/125)) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 =
      (597647/54880000) * ((-7)*x+0*y+2)^4 +
      (7079691/67639600000) * ((-7)*x+0*y+2)^3 * (3451*x+(-3500)*y+1507)^1 +
      (36494887/676396000) * ((-7)*x+0*y+2)^3 * (0*x+7*y+(-4))^1 +
      (121865463/333463228000000) * ((-7)*x+0*y+2)^2 * (3451*x+(-3500)*y+1507)^2 +
      (121123991/333463228000) * ((-7)*x+0*y+2)^2 * (3451*x+(-3500)*y+1507)^1 * (0*x+7*y+(-4))^1 +
      (312127889/3402686000) * ((-7)*x+0*y+2)^2 * (0*x+7*y+(-4))^2 +
      (711757/1284354464093750) * ((-7)*x+0*y+2)^1 * (3451*x+(-3500)*y+1507)^3 +
      (161681/209690524750) * ((-7)*x+0*y+2)^1 * (3451*x+(-3500)*y+1507)^2 * (0*x+7*y+(-4))^1 +
      (3724498651/10274835712750) * ((-7)*x+0*y+2)^1 * (3451*x+(-3500)*y+1507)^1 * (0*x+7*y+(-4))^2 +
      (2373656302/41099342851) * ((-7)*x+0*y+2)^1 * (0*x+7*y+(-4))^3 +
      (14004/45227625057015625) * (3451*x+(-3500)*y+1507)^4 +
      (7523/14472840018245) * (3451*x+(-3500)*y+1507)^3 * (0*x+7*y+(-4))^1 +
      (231288637/723642000912250) * (3451*x+(-3500)*y+1507)^2 * (0*x+7*y+(-4))^2 +
      (244832548/2894568003649) * (3451*x+(-3500)*y+1507)^1 * (0*x+7*y+(-4))^3 +
      (23186637000/2894568003649) * (0*x+7*y+(-4))^4 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert22 (x y : ℝ) (h0 : 0 ≤ ((-500)*x+(-500)*y+499)) (h1 : 0 ≤ (7*x+0*y+(-1))) (h2 : 0 ≤ ((-3451)*x+3500*y+(-1507))) :
    0 ≤ (((1461313/998000)*x+(47/1000)) + ((1239/1996)*y+(761/2000)) - ((1239/1996)*(x+y)+(761/2000)))^2 + x * ((-(91/40))*x+(104/125)) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 := by
  have e : (((1461313/998000)*x+(47/1000)) + ((1239/1996)*y+(761/2000)) - ((1239/1996)*(x+y)+(761/2000)))^2 + x * ((-(91/40))*x+(104/125)) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 =
      (4183529/155566820864160000) * ((-500)*x+(-500)*y+499)^4 +
      (36494887/1958293314000000) * ((-500)*x+(-500)*y+499)^3 * (7*x+0*y+(-1))^1 +
      (16045391/972292630401000000) * ((-500)*x+(-500)*y+499)^3 * ((-3451)*x+3500*y+(-1507))^1 +
      (2184895223/493024500000000) * ((-500)*x+(-500)*y+499)^2 * (7*x+0*y+(-1))^2 +
      (518344493/63463209250000000) * ((-500)*x+(-500)*y+499)^2 * (7*x+0*y+(-1))^1 * ((-3451)*x+3500*y+(-1507))^1 +
      (577585789/141792675266812500000) * ((-500)*x+(-500)*y+499)^2 * ((-3451)*x+3500*y+(-1507))^2 +
      (1186828151/3041062500000) * ((-500)*x+(-500)*y+499)^1 * (7*x+0*y+(-1))^3 +
      (13972837769/12079100250000000) * ((-500)*x+(-500)*y+499)^1 * (7*x+0*y+(-1))^2 * ((-3451)*x+3500*y+(-1507))^1 +
      (5161444867/3998182182750000000) * ((-500)*x+(-500)*y+499)^1 * (7*x+0*y+(-1))^1 * ((-3451)*x+3500*y+(-1507))^2 +
      (1390827359/2977646180603062500000) * ((-500)*x+(-500)*y+499)^1 * ((-3451)*x+3500*y+(-1507))^3 +
      (23186637/3062500000) * (7*x+0*y+(-1))^4 +
      (768503069/21287437500000) * (7*x+0*y+(-1))^3 * ((-3451)*x+3500*y+(-1507))^1 +
      (13369252649/169107403500000000) * (7*x+0*y+(-1))^2 * ((-3451)*x+3500*y+(-1507))^2 +
      (1210178833/16792365167550000000) * (7*x+0*y+(-1))^1 * ((-3451)*x+3500*y+(-1507))^3 +
      (3419608561/166748186113771500000000) * ((-3451)*x+3500*y+(-1507))^4 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert23 (x y : ℝ) (h0 : 0 ≤ ((-7)*x+0*y+2)) (h1 : 0 ≤ (3500*x+(-3500)*y+2493)) (h2 : 0 ≤ (500*x+500*y+(-499))) :
    0 ≤ (((1461313/998000)*x+(47/1000)) + ((1239/1996)*y+(761/2000)) - (0*(x+y)+1))^2 + x * ((-(91/40))*x+(104/125)) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 := by
  have e : (((1461313/998000)*x+(47/1000)) + ((1239/1996)*y+(761/2000)) - (0*(x+y)+1))^2 + x * ((-(91/40))*x+(104/125)) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 =
      (3419608561/171500000000) * ((-7)*x+0*y+2)^4 +
      (1210178833/17150000000000) * ((-7)*x+0*y+2)^3 * (3500*x+(-3500)*y+2493)^1 +
      (1240567082267/1222550000000000) * ((-7)*x+0*y+2)^3 * (500*x+500*y+(-499))^1 +
      (13369252649/171500000000000000) * ((-7)*x+0*y+2)^2 * (3500*x+(-3500)*y+2493)^2 +
      (17467887163851/6112750000000000000) * ((-7)*x+0*y+2)^2 * (3500*x+(-3500)*y+2493)^1 * (500*x+500*y+(-499))^1 +
      (2242815999952807/124500500000000000000) * ((-7)*x+0*y+2)^2 * (500*x+500*y+(-499))^2 +
      (768503069/21437500000000000000) * ((-7)*x+0*y+2)^1 * (3500*x+(-3500)*y+2493)^3 +
      (3895785335543/1528187500000000000000) * ((-7)*x+0*y+2)^1 * (3500*x+(-3500)*y+2493)^2 * (500*x+500*y+(-499))^1 +
      (532025526367101/15562562500000000000000) * ((-7)*x+0*y+2)^1 * (3500*x+(-3500)*y+2493)^1 * (500*x+500*y+(-499))^2 +
      (1971539834817819/15562562500000000000000) * ((-7)*x+0*y+2)^1 * (500*x+500*y+(-499))^3 +
      (23186637/3062500000000000000000) * (3500*x+(-3500)*y+2493)^4 +
      (43090927363/54578125000000000000000) * (3500*x+(-3500)*y+2493)^3 * (500*x+500*y+(-499))^1 +
      (125305388438411/7781281250000000000000000) * (3500*x+(-3500)*y+2493)^2 * (500*x+500*y+(-499))^2 +
      (466002361829459/3890640625000000000000000) * (3500*x+(-3500)*y+2493)^1 * (500*x+500*y+(-499))^3 +
      (4699701829889213/15562562500000000000000000) * (500*x+500*y+(-499))^4 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert24 (x y : ℝ) (h0 : 0 ≤ (0*x+(-500)*y+499)) (h1 : 0 ≤ (7*x+0*y+(-1))) (h2 : 0 ≤ ((-3500)*x+3500*y+(-2493))) :
    0 ≤ (((1461313/998000)*x+(47/1000)) + ((1239/1996)*y+(761/2000)) - (0*(x+y)+1))^2 + x * ((-(91/40))*x+(104/125)) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 := by
  have e : (((1461313/998000)*x+(47/1000)) + ((1239/1996)*y+(761/2000)) - (0*(x+y)+1))^2 + x * ((-(91/40))*x+(104/125)) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 =
      (23937259927/31250000000000000000) * (0*x+(-500)*y+499)^4 +
      (1240567082267/3118750000000000000) * (0*x+(-500)*y+499)^3 * (7*x+0*y+(-1))^1 +
      (2502244477689/3898437500000000000000) * (0*x+(-500)*y+499)^3 * ((-3500)*x+3500*y+(-2493))^1 +
      (2242815999952807/31125125000000000000) * (0*x+(-500)*y+499)^2 * (7*x+0*y+(-1))^2 +
      (2555452552644499/10893793750000000000000) * (0*x+(-500)*y+499)^2 * (7*x+0*y+(-1))^1 * ((-3500)*x+3500*y+(-2493))^1 +
      (5136726848433183/27234484375000000000000000) * (0*x+(-500)*y+499)^2 * ((-3500)*x+3500*y+(-2493))^2 +
      (281648547831117/54468968750000000) * (0*x+(-500)*y+499)^1 * (7*x+0*y+(-1))^3 +
      (409808033457901/15562562500000000000) * (0*x+(-500)*y+499)^1 * (7*x+0*y+(-1))^2 * ((-3500)*x+3500*y+(-2493))^1 +
      (68078122177251/1556256250000000000000) * (0*x+(-500)*y+499)^1 * (7*x+0*y+(-1))^1 * ((-3500)*x+3500*y+(-2493))^2 +
      (320336116661473/13617242187500000000000000) * (0*x+(-500)*y+499)^1 * ((-3500)*x+3500*y+(-2493))^3 +
      (13701754606091/108937937500000) * (7*x+0*y+(-1))^4 +
      (48618511480731/54468968750000000) * (7*x+0*y+(-1))^3 * ((-3500)*x+3500*y+(-2493))^1 +
      (506991860815401/217875875000000000000) * (7*x+0*y+(-1))^2 * ((-3500)*x+3500*y+(-2493))^2 +
      (4079937049831/1556256250000000000000) * (7*x+0*y+(-1))^1 * ((-3500)*x+3500*y+(-2493))^3 +
      (57937787669889/54468968750000000000000000) * ((-3500)*x+3500*y+(-2493))^4 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert25 (x y : ℝ) (h0 : 0 ≤ ((-7)*x+0*y+3)) (h1 : 0 ≤ (1*x+(-1)*y+0)) (h2 : 0 ≤ (0*x+7*y+(-2))) :
    0 ≤ (((218211/199600)*x+(153/1000)) + ((218211/199600)*y+(153/1000)) - ((1239/1996)*(x+y)+(761/2000)))^2 + x * ((-(637/500))*x+(273/500)) * y^2 + y * ((-(637/500))*y+(273/500)) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 := by
  have e : (((218211/199600)*x+(153/1000)) + ((218211/199600)*y+(153/1000)) - ((1239/1996)*(x+y)+(761/2000)))^2 + x * ((-(637/500))*x+(273/500)) * y^2 + y * ((-(637/500))*y+(273/500)) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 =
      (1155169/196000000) * ((-7)*x+0*y+3)^4 +
      (3104803/14000000) * ((-7)*x+0*y+3)^3 * (1*x+(-1)*y+0)^1 +
      (974817/24500000) * ((-7)*x+0*y+3)^3 * (0*x+7*y+(-2))^1 +
      (12382829/4000000) * ((-7)*x+0*y+3)^2 * (1*x+(-1)*y+0)^2 +
      (14243249/14000000) * ((-7)*x+0*y+3)^2 * (1*x+(-1)*y+0)^1 * (0*x+7*y+(-2))^1 +
      (8394347/98000000) * ((-7)*x+0*y+3)^2 * (0*x+7*y+(-2))^2 +
      (18825653/1000000) * ((-7)*x+0*y+3)^1 * (1*x+(-1)*y+0)^3 +
      (17213719/2000000) * ((-7)*x+0*y+3)^1 * (1*x+(-1)*y+0)^2 * (0*x+7*y+(-2))^1 +
      (18716189/14000000) * ((-7)*x+0*y+3)^1 * (1*x+(-1)*y+0)^1 * (0*x+7*y+(-2))^2 +
      (1720307/24500000) * ((-7)*x+0*y+3)^1 * (0*x+7*y+(-2))^3 +
      (42006769/1000000) * (1*x+(-1)*y+0)^4 +
      (24044083/1000000) * (1*x+(-1)*y+0)^3 * (0*x+7*y+(-2))^1 +
      (20600709/4000000) * (1*x+(-1)*y+0)^2 * (0*x+7*y+(-2))^2 +
      (6849743/14000000) * (1*x+(-1)*y+0)^1 * (0*x+7*y+(-2))^3 +
      (3409129/196000000) * (0*x+7*y+(-2))^4 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert26 (x y : ℝ) (h0 : 0 ≤ (0*x+(-7)*y+3)) (h1 : 0 ≤ (7*x+0*y+(-2))) (h2 : 0 ≤ ((-1)*x+1*y+0)) :
    0 ≤ (((218211/199600)*x+(153/1000)) + ((218211/199600)*y+(153/1000)) - ((1239/1996)*(x+y)+(761/2000)))^2 + x * ((-(637/500))*x+(273/500)) * y^2 + y * ((-(637/500))*y+(273/500)) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 := by
  have e : (((218211/199600)*x+(153/1000)) + ((218211/199600)*y+(153/1000)) - ((1239/1996)*(x+y)+(761/2000)))^2 + x * ((-(637/500))*x+(273/500)) * y^2 + y * ((-(637/500))*y+(273/500)) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 =
      (1155169/196000000) * (0*x+(-7)*y+3)^4 +
      (974817/24500000) * (0*x+(-7)*y+3)^3 * (7*x+0*y+(-2))^1 +
      (3104803/14000000) * (0*x+(-7)*y+3)^3 * ((-1)*x+1*y+0)^1 +
      (8394347/98000000) * (0*x+(-7)*y+3)^2 * (7*x+0*y+(-2))^2 +
      (14243249/14000000) * (0*x+(-7)*y+3)^2 * (7*x+0*y+(-2))^1 * ((-1)*x+1*y+0)^1 +
      (12382829/4000000) * (0*x+(-7)*y+3)^2 * ((-1)*x+1*y+0)^2 +
      (1720307/24500000) * (0*x+(-7)*y+3)^1 * (7*x+0*y+(-2))^3 +
      (18716189/14000000) * (0*x+(-7)*y+3)^1 * (7*x+0*y+(-2))^2 * ((-1)*x+1*y+0)^1 +
      (17213719/2000000) * (0*x+(-7)*y+3)^1 * (7*x+0*y+(-2))^1 * ((-1)*x+1*y+0)^2 +
      (18825653/1000000) * (0*x+(-7)*y+3)^1 * ((-1)*x+1*y+0)^3 +
      (3409129/196000000) * (7*x+0*y+(-2))^4 +
      (6849743/14000000) * (7*x+0*y+(-2))^3 * ((-1)*x+1*y+0)^1 +
      (20600709/4000000) * (7*x+0*y+(-2))^2 * ((-1)*x+1*y+0)^2 +
      (24044083/1000000) * (7*x+0*y+(-2))^1 * ((-1)*x+1*y+0)^3 +
      (42006769/1000000) * ((-1)*x+1*y+0)^4 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert27 (x y : ℝ) (h0 : 0 ≤ ((-7)*x+0*y+3)) (h1 : 0 ≤ (3451*x+(-3500)*y+514)) (h2 : 0 ≤ (0*x+7*y+(-3))) :
    0 ≤ (((218211/199600)*x+(153/1000)) + ((15883/19960)*y+(561/2000)) - ((1239/1996)*(x+y)+(761/2000)))^2 + x * ((-(637/500))*x+(273/500)) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 := by
  have e : (((218211/199600)*x+(153/1000)) + ((15883/19960)*y+(561/2000)) - ((1239/1996)*(x+y)+(761/2000)))^2 + x * ((-(637/500))*x+(273/500)) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 =
      (857281/49000000) * ((-7)*x+0*y+3)^4 +
      (3434869/24157000000) * ((-7)*x+0*y+3)^3 * (3451*x+(-3500)*y+514)^1 +
      (33918301/483140000) * ((-7)*x+0*y+3)^3 * (0*x+7*y+(-3))^1 +
      (20600709/47637604000000) * ((-7)*x+0*y+3)^2 * (3451*x+(-3500)*y+514)^2 +
      (193749631/476376040000) * ((-7)*x+0*y+3)^2 * (3451*x+(-3500)*y+514)^1 * (0*x+7*y+(-3))^1 +
      (1319323427/13610744000) * ((-7)*x+0*y+3)^2 * (0*x+7*y+(-3))^2 +
      (6849743/11742669386000000) * ((-7)*x+0*y+3)^1 * (3451*x+(-3500)*y+514)^3 +
      (90241693/117426693860000) * ((-7)*x+0*y+3)^1 * (3451*x+(-3500)*y+514)^2 * (0*x+7*y+(-3))^1 +
      (7909102393/23485338772000) * ((-7)*x+0*y+3)^1 * (3451*x+(-3500)*y+514)^1 * (0*x+7*y+(-3))^2 +
      (2309804593/46970677544) * ((-7)*x+0*y+3)^1 * (0*x+7*y+(-3))^3 +
      (200537/681074824388000000) * (3451*x+(-3500)*y+514)^4 +
      (3210021/6810748243880000) * (3451*x+(-3500)*y+514)^3 * (0*x+7*y+(-3))^1 +
      (10425659/38918561393600) * (3451*x+(-3500)*y+514)^2 * (0*x+7*y+(-3))^2 +
      (83931915/1362149648776) * (3451*x+(-3500)*y+514)^1 * (0*x+7*y+(-3))^3 +
      (2962420625/681074824388) * (0*x+7*y+(-3))^4 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert28 (x y : ℝ) (h0 : 0 ≤ ((-500)*x+(-500)*y+499)) (h1 : 0 ≤ (3500*x+(-3451)*y+479)) (h2 : 0 ≤ ((-3451)*x+3500*y+(-514))) :
    0 ≤ (((218211/199600)*x+(153/1000)) + ((15883/19960)*y+(561/2000)) - ((1239/1996)*(x+y)+(761/2000)))^2 + x * ((-(637/500))*x+(273/500)) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 := by
  have e : (((218211/199600)*x+(153/1000)) + ((15883/19960)*y+(561/2000)) - ((1239/1996)*(x+y)+(761/2000)))^2 + x * ((-(637/500))*x+(273/500)) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 =
      (42006769/972292630401000000) * ((-500)*x+(-500)*y+499)^4 +
      (33918301/19445852608020000) * ((-500)*x+(-500)*y+499)^3 * (3500*x+(-3451)*y+479)^1 +
      (339113857/194458526080200000) * ((-500)*x+(-500)*y+499)^3 * ((-3451)*x+3500*y+(-514))^1 +
      (1319323427/54448387302456000) * ((-500)*x+(-500)*y+499)^2 * (3500*x+(-3451)*y+479)^2 +
      (527752867/10889677460491200) * ((-500)*x+(-500)*y+499)^2 * (3500*x+(-3451)*y+479)^1 * ((-3451)*x+3500*y+(-514))^1 +
      (26389448167/1088967746049120000) * ((-500)*x+(-500)*y+499)^2 * ((-3451)*x+3500*y+(-514))^2 +
      (2309804593/18675796844742408) * ((-500)*x+(-500)*y+499)^1 * (3500*x+(-3451)*y+479)^3 +
      (433379353459/1167237302796400500) * ((-500)*x+(-500)*y+499)^1 * (3500*x+(-3451)*y+479)^2 * ((-3451)*x+3500*y+(-514))^1 +
      (3469490995757/9337898422371204000) * ((-500)*x+(-500)*y+499)^1 * (3500*x+(-3451)*y+479)^1 * ((-3451)*x+3500*y+(-514))^2 +
      (46294331449/373515936894848160) * ((-500)*x+(-500)*y+499)^1 * ((-3451)*x+3500*y+(-514))^3 +
      (50361150625/457557022696188996) * (3500*x+(-3451)*y+479)^4 +
      (202330380883/457557022696188996) * (3500*x+(-3451)*y+479)^3 * ((-3451)*x+3500*y+(-514))^1 +
      (152431651563773/228778511348094498000) * (3500*x+(-3451)*y+479)^2 * ((-3451)*x+3500*y+(-514))^2 +
      (408359954851/915114045392377992) * (3500*x+(-3451)*y+479)^1 * ((-3451)*x+3500*y+(-514))^3 +
      (205143617225/1830228090784755984) * ((-3451)*x+3500*y+(-514))^4 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert29 (x y : ℝ) (h0 : 0 ≤ (0*x+(-7)*y+4)) (h1 : 0 ≤ (7*x+0*y+(-2))) (h2 : 0 ≤ ((-3500)*x+3451*y+(-479))) :
    0 ≤ (((218211/199600)*x+(153/1000)) + ((15883/19960)*y+(561/2000)) - ((1239/1996)*(x+y)+(761/2000)))^2 + x * ((-(637/500))*x+(273/500)) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 := by
  have e : (((218211/199600)*x+(153/1000)) + ((15883/19960)*y+(561/2000)) - ((1239/1996)*(x+y)+(761/2000)))^2 + x * ((-(637/500))*x+(273/500)) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 =
      (857281/49000000) * (0*x+(-7)*y+4)^4 +
      (339113857/4831400000) * (0*x+(-7)*y+4)^3 * (7*x+0*y+(-2))^1 +
      (1692737/12078500000) * (0*x+(-7)*y+4)^3 * ((-3500)*x+3451*y+(-479))^1 +
      (26389448167/272214880000) * (0*x+(-7)*y+4)^2 * (7*x+0*y+(-2))^2 +
      (486197973/1190940100000) * (0*x+(-7)*y+4)^2 * (7*x+0*y+(-2))^1 * ((-3500)*x+3451*y+(-479))^1 +
      (5095361/11909401000000) * (0*x+(-7)*y+4)^2 * ((-3500)*x+3451*y+(-479))^2 +
      (46294331449/939413550880) * (0*x+(-7)*y+4)^1 * (7*x+0*y+(-2))^3 +
      (165308195649/469706775440000) * (0*x+(-7)*y+4)^1 * (7*x+0*y+(-2))^2 * ((-3500)*x+3451*y+(-479))^1 +
      (941411721/1174266938600000) * (0*x+(-7)*y+4)^1 * (7*x+0*y+(-2))^1 * ((-3500)*x+3451*y+(-479))^2 +
      (54116/91739604578125) * (0*x+(-7)*y+4)^1 * ((-3500)*x+3451*y+(-479))^3 +
      (205143617225/46313088058384) * (7*x+0*y+(-2))^4 +
      (33981431089/463130880583840) * (7*x+0*y+(-2))^3 * ((-3500)*x+3451*y+(-479))^1 +
      (147158730289/463130880583840000) * (7*x+0*y+(-2))^2 * ((-3500)*x+3451*y+(-479))^2 +
      (9629051/18091050022806250) * (7*x+0*y+(-2))^1 * ((-3500)*x+3451*y+(-479))^3 +
      (14004/45227625057015625) * ((-3500)*x+3451*y+(-479))^4 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert30 (x y : ℝ) (h0 : 0 ≤ (0*x+(-7)*y+4)) (h1 : 0 ≤ (500*x+500*y+(-499))) (h2 : 0 ≤ ((-7)*x+0*y+3)) :
    0 ≤ (((218211/199600)*x+(153/1000)) + ((15883/19960)*y+(561/2000)) - (0*(x+y)+1))^2 + x * ((-(637/500))*x+(273/500)) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 := by
  have e : (((218211/199600)*x+(153/1000)) + ((15883/19960)*y+(561/2000)) - (0*(x+y)+1))^2 + x * ((-(637/500))*x+(273/500)) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 =
      (50361150625/470596) * (0*x+(-7)*y+4)^4 +
      (419244579095/67093544) * (0*x+(-7)*y+4)^3 * (500*x+500*y+(-499))^1 +
      (202330380883/470596) * (0*x+(-7)*y+4)^3 * ((-7)*x+0*y+3)^1 +
      (130672237255801/956562241600) * (0*x+(-7)*y+4)^2 * (500*x+500*y+(-499))^2 +
      (39471912170249/2096673250) * (0*x+(-7)*y+4)^2 * (500*x+500*y+(-499))^1 * ((-7)*x+0*y+3)^1 +
      (152431651563773/235298000) * (0*x+(-7)*y+4)^2 * ((-7)*x+0*y+3)^2 +
      (1131958406211/854073430000) * (0*x+(-7)*y+4)^1 * (500*x+500*y+(-499))^3 +
      (1312142480788169/4782811208000) * (0*x+(-7)*y+4)^1 * (500*x+500*y+(-499))^2 * ((-7)*x+0*y+3)^1 +
      (634312257903399/33546772000) * (0*x+(-7)*y+4)^1 * (500*x+500*y+(-499))^1 * ((-7)*x+0*y+3)^2 +
      (408359954851/941192) * (0*x+(-7)*y+4)^1 * ((-7)*x+0*y+3)^3 +
      (14688556401/3050262250000) * (500*x+500*y+(-499))^4 +
      (11365280777027/8540734300000) * (500*x+500*y+(-499))^3 * ((-7)*x+0*y+3)^1 +
      (13177180804068889/95656224160000) * (500*x+500*y+(-499))^2 * ((-7)*x+0*y+3)^2 +
      (8495354549011/1341870880) * (500*x+500*y+(-499))^1 * ((-7)*x+0*y+3)^3 +
      (205143617225/1882384) * ((-7)*x+0*y+3)^4 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert31 (x y : ℝ) (h0 : 0 ≤ ((-500)*x+(-500)*y+499)) (h1 : 0 ≤ (7*x+0*y+(-2))) (h2 : 0 ≤ (0*x+7*y+(-4))) :
    0 ≤ (((218211/199600)*x+(153/1000)) + ((1239/1996)*y+(761/2000)) - ((1239/1996)*(x+y)+(761/2000)))^2 + x * ((-(637/500))*x+(273/500)) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 := by
  have e : (((218211/199600)*x+(153/1000)) + ((1239/1996)*y+(761/2000)) - ((1239/1996)*(x+y)+(761/2000)))^2 + x * ((-(637/500))*x+(273/500)) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 =
      (686196/923012756265625) * ((-500)*x+(-500)*y+499)^4 +
      (67403357/369205102506250) * ((-500)*x+(-500)*y+499)^3 * (7*x+0*y+(-2))^1 +
      (52661/295364082005) * ((-500)*x+(-500)*y+499)^3 * (0*x+7*y+(-4))^1 +
      (147158730289/9451650624160000) * ((-500)*x+(-500)*y+499)^2 * (7*x+0*y+(-2))^2 +
      (426756387/14768204100250) * ((-500)*x+(-500)*y+499)^2 * (7*x+0*y+(-2))^1 * (0*x+7*y+(-4))^1 +
      (231288637/14768204100250) * ((-500)*x+(-500)*y+499)^2 * (0*x+7*y+(-4))^2 +
      (33981431089/66161554369120) * ((-500)*x+(-500)*y+499)^1 * (7*x+0*y+(-2))^3 +
      (2027224622601/1654038859228000) * ((-500)*x+(-500)*y+499)^1 * (7*x+0*y+(-2))^2 * (0*x+7*y+(-4))^1 +
      (40075898137/29536408200500) * ((-500)*x+(-500)*y+499)^1 * (7*x+0*y+(-2))^1 * (0*x+7*y+(-4))^2 +
      (244832548/413509714807) * ((-500)*x+(-500)*y+499)^1 * (0*x+7*y+(-4))^3 +
      (205143617225/46313088058384) * (7*x+0*y+(-2))^4 +
      (117773526601/23156544029192) * (7*x+0*y+(-2))^3 * (0*x+7*y+(-4))^1 +
      (47067208962273/5789136007298000) * (7*x+0*y+(-2))^2 * (0*x+7*y+(-4))^2 +
      (46355919959/2894568003649) * (7*x+0*y+(-2))^1 * (0*x+7*y+(-4))^3 +
      (23186637000/2894568003649) * (0*x+7*y+(-4))^4 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert32 (x y : ℝ) (h0 : 0 ≤ (0*x+7*y+(-4))) (h1 : 0 ≤ ((-493)*x+(-500)*y+497)) (h2 : 0 ≤ (500*x+500*y+(-499))) :
    0 ≤ (((218211/199600)*x+(153/1000)) + ((1239/1996)*y+(761/2000)) - (0*(x+y)+1))^2 + x * ((-(637/500))*x+(273/500)) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 := by
  have e : (((218211/199600)*x+(153/1000)) + ((1239/1996)*y+(761/2000)) - (0*(x+y)+1))^2 + x * ((-(637/500))*x+(273/500)) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 =
      (23186637000/2894568003649) * (0*x+7*y+(-4))^4 +
      (46355919959/2894568003649) * (0*x+7*y+(-4))^3 * ((-493)*x+(-500)*y+497)^1 +
      (47370999589/2929796011807) * (0*x+7*y+(-4))^3 * (500*x+500*y+(-499))^1 +
      (47067208962273/5789136007298000) * (0*x+7*y+(-4))^2 * ((-493)*x+(-500)*y+497)^2 +
      (25363332079373/1464898005903500) * (0*x+7*y+(-4))^2 * ((-493)*x+(-500)*y+497)^1 * (500*x+500*y+(-499))^1 +
      (27192342713/2965452758401) * (0*x+7*y+(-4))^2 * (500*x+500*y+(-499))^2 +
      (117773526601/23156544029192) * (0*x+7*y+(-4))^1 * ((-493)*x+(-500)*y+497)^3 +
      (194714809225899/11719184047228000) * (0*x+7*y+(-4))^1 * ((-493)*x+(-500)*y+497)^2 * (500*x+500*y+(-499))^1 +
      (26595306110637/1482726379200500) * (0*x+7*y+(-4))^1 * ((-493)*x+(-500)*y+497)^1 * (500*x+500*y+(-499))^2 +
      (4818032567/751889644625) * (0*x+7*y+(-4))^1 * (500*x+500*y+(-499))^3 +
      (205143617225/46313088058384) * ((-493)*x+(-500)*y+497)^4 +
      (8495354549011/468767361889120) * ((-493)*x+(-500)*y+497)^3 * (500*x+500*y+(-499))^1 +
      (13177180804068889/474472441344160000) * ((-493)*x+(-500)*y+497)^2 * (500*x+500*y+(-499))^2 +
      (11365280777027/601511715700000) * ((-493)*x+(-500)*y+497)^1 * (500*x+500*y+(-499))^3 +
      (14688556401/3050262250000) * (500*x+500*y+(-499))^4 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert33 (x y : ℝ) (h0 : 0 ≤ ((-7)*x+0*y+3)) (h1 : 0 ≤ (7000*x+(-3500)*y+493)) (h2 : 0 ≤ (493*x+500*y+(-497))) :
    0 ≤ (((218211/199600)*x+(153/1000)) + ((1239/1996)*y+(761/2000)) - (0*(x+y)+1))^2 + x * ((-(637/500))*x+(273/500)) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 := by
  have e : (((218211/199600)*x+(153/1000)) + ((1239/1996)*y+(761/2000)) - (0*(x+y)+1))^2 + x * ((-(637/500))*x+(273/500)) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 =
      (23186637/3062500000) * ((-7)*x+0*y+3)^4 +
      (47370999589/4563167875000000) * ((-7)*x+0*y+3)^3 * (7000*x+(-3500)*y+493)^1 +
      (423855381041/651881125000000) * ((-7)*x+0*y+3)^3 * (493*x+500*y+(-497))^1 +
      (27192342713/6799184018100250000) * ((-7)*x+0*y+3)^2 * (7000*x+(-3500)*y+493)^2 +
      (141553444357643/121414000323218750000) * ((-7)*x+0*y+3)^2 * (7000*x+(-3500)*y+493)^1 * (493*x+500*y+(-497))^1 +
      (2695926600262509/277517715024500000000) * ((-7)*x+0*y+3)^2 * (493*x+500*y+(-497))^2 +
      (4818032567/2537795434755918312500) * ((-7)*x+0*y+3)^1 * (7000*x+(-3500)*y+493)^3 +
      (209609001667/290033763972104950000) * ((-7)*x+0*y+3)^1 * (7000*x+(-3500)*y+493)^2 * (493*x+500*y+(-497))^1 +
      (2509298880650947/207166974265789250000000) * ((-7)*x+0*y+3)^1 * (7000*x+(-3500)*y+493)^1 * (493*x+500*y+(-497))^2 +
      (10363682018087629/207166974265789250000000) * ((-7)*x+0*y+3)^1 * (493*x+500*y+(-497))^3 +
      (14688556401/15155714336362344162250000) * (7000*x+(-3500)*y+493)^4 +
      (712403574231/4330204096103526903500000) * (7000*x+(-3500)*y+493)^3 * (493*x+500*y+(-497))^1 +
      (19109444296977/4948804681261173604000000) * (7000*x+(-3500)*y+493)^2 * (493*x+500*y+(-497))^2 +
      (77214446477259/2474402340630586802000000) * (7000*x+(-3500)*y+493)^1 * (493*x+500*y+(-497))^3 +
      (412385853009921/4948804681261173604000000) * (493*x+500*y+(-497))^4 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert34 (x y : ℝ) (h0 : 0 ≤ (0*x+(-500)*y+499)) (h1 : 0 ≤ (7*x+0*y+(-2))) (h2 : 0 ≤ ((-7000)*x+3500*y+(-493))) :
    0 ≤ (((218211/199600)*x+(153/1000)) + ((1239/1996)*y+(761/2000)) - (0*(x+y)+1))^2 + x * ((-(637/500))*x+(273/500)) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 := by
  have e : (((218211/199600)*x+(153/1000)) + ((1239/1996)*y+(761/2000)) - (0*(x+y)+1))^2 + x * ((-(637/500))*x+(273/500)) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 =
      (1136145213/62500000000000000000) * (0*x+(-500)*y+499)^4 +
      (2966987667287/62375000000000000000) * (0*x+(-500)*y+499)^3 * (7*x+0*y+(-2))^1 +
      (301636491541/7796875000000000000000) * (0*x+(-500)*y+499)^3 * ((-7000)*x+3500*y+(-493))^1 +
      (2695926600262509/124500500000000000000) * (0*x+(-500)*y+499)^2 * (7*x+0*y+(-2))^2 +
      (1158121366570877/31125125000000000000000) * (0*x+(-500)*y+499)^2 * (7*x+0*y+(-2))^1 * ((-7000)*x+3500*y+(-493))^1 +
      (125305388438411/7781281250000000000000000) * (0*x+(-500)*y+499)^2 * ((-7000)*x+3500*y+(-493))^2 +
      (1480526002583947/435751750000000000) * (0*x+(-500)*y+499)^1 * (7*x+0*y+(-2))^3 +
      (3990152405420509/435751750000000000000) * (0*x+(-500)*y+499)^1 * (7*x+0*y+(-2))^2 * ((-7000)*x+3500*y+(-493))^1 +
      (255341047031911/31125125000000000000000) * (0*x+(-500)*y+499)^1 * (7*x+0*y+(-2))^1 * ((-7000)*x+3500*y+(-493))^2 +
      (66571765975637/27234484375000000000000000) * (0*x+(-500)*y+499)^1 * ((-7000)*x+3500*y+(-493))^3 +
      (1202291116647/6972028000000) * (7*x+0*y+(-2))^4 +
      (280892294958421/435751750000000000) * (7*x+0*y+(-2))^3 * ((-7000)*x+3500*y+(-493))^1 +
      (782324047939787/871503500000000000000) * (7*x+0*y+(-2))^2 * ((-7000)*x+3500*y+(-493))^2 +
      (120109971113137/217875875000000000000000) * (7*x+0*y+(-2))^1 * ((-7000)*x+3500*y+(-493))^3 +
      (13701754606091/108937937500000000000000000) * ((-7000)*x+3500*y+(-493))^4 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert35 (x y : ℝ) (h0 : 0 ≤ ((-500)*x+(-500)*y+499)) (h1 : 0 ≤ (7*x+0*y+(-3))) (h2 : 0 ≤ (0*x+7*y+(-3))) :
    0 ≤ (((15883/19960)*x+(561/2000)) + ((15883/19960)*y+(561/2000)) - ((1239/1996)*(x+y)+(761/2000)))^2 + x * (0*x+0) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 := by
  have e : (((15883/19960)*x+(561/2000)) + ((15883/19960)*y+(561/2000)) - ((1239/1996)*(x+y)+(761/2000)))^2 + x * (0*x+0) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 =
      (9826313/13899486212000000) * ((-500)*x+(-500)*y+499)^4 +
      (22470147/138994862120000) * ((-500)*x+(-500)*y+499)^3 * (7*x+0*y+(-3))^1 +
      (22470147/138994862120000) * ((-500)*x+(-500)*y+499)^3 * (0*x+7*y+(-3))^1 +
      (72979613/5559794484800) * ((-500)*x+(-500)*y+499)^2 * (7*x+0*y+(-3))^2 +
      (67260813/2779897242400) * ((-500)*x+(-500)*y+499)^2 * (7*x+0*y+(-3))^1 * (0*x+7*y+(-3))^1 +
      (72979613/5559794484800) * ((-500)*x+(-500)*y+499)^2 * (0*x+7*y+(-3))^2 +
      (83931915/194592806968) * ((-500)*x+(-500)*y+499)^1 * (7*x+0*y+(-3))^3 +
      (194607745/194592806968) * ((-500)*x+(-500)*y+499)^1 * (7*x+0*y+(-3))^2 * (0*x+7*y+(-3))^1 +
      (194607745/194592806968) * ((-500)*x+(-500)*y+499)^1 * (7*x+0*y+(-3))^1 * (0*x+7*y+(-3))^2 +
      (83931915/194592806968) * ((-500)*x+(-500)*y+499)^1 * (0*x+7*y+(-3))^3 +
      (2962420625/681074824388) * (7*x+0*y+(-3))^4 +
      (23985625/3474871553) * (7*x+0*y+(-3))^3 * (0*x+7*y+(-3))^1 +
      (1738761875/340537412194) * (7*x+0*y+(-3))^2 * (0*x+7*y+(-3))^2 +
      (23985625/3474871553) * (7*x+0*y+(-3))^1 * (0*x+7*y+(-3))^3 +
      (2962420625/681074824388) * (0*x+7*y+(-3))^4 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert36 (x y : ℝ) (h0 : 0 ≤ ((-7)*x+0*y+4)) (h1 : 0 ≤ (3500*x+(-49)*y+(-1972))) (h2 : 0 ≤ (0*x+7*y+(-3))) :
    0 ≤ (((15883/19960)*x+(561/2000)) + ((15883/19960)*y+(561/2000)) - (0*(x+y)+1))^2 + x * (0*x+0) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 := by
  have e : (((15883/19960)*x+(561/2000)) + ((15883/19960)*y+(561/2000)) - (0*(x+y)+1))^2 + x * (0*x+0) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 =
      (50361150625/470596) * ((-7)*x+0*y+4)^4 +
      (419244579095/469654808) * ((-7)*x+0*y+4)^3 * (3500*x+(-49)*y+(-1972))^1 +
      (1399034186595/67093544) * ((-7)*x+0*y+4)^3 * (0*x+7*y+(-3))^1 +
      (130672237255801/46871549838400) * ((-7)*x+0*y+4)^2 * (3500*x+(-49)*y+(-1972))^2 +
      (424555588252801/3347967845600) * ((-7)*x+0*y+4)^2 * (3500*x+(-49)*y+(-1972))^1 * (0*x+7*y+(-3))^1 +
      (111643765928543/136651748800) * ((-7)*x+0*y+4)^2 * (0*x+7*y+(-3))^2 +
      (1131958406211/292947186490000) * ((-7)*x+0*y+4)^1 * (3500*x+(-49)*y+(-1972))^3 +
      (21512635112691/83699196140000) * ((-7)*x+0*y+4)^1 * (3500*x+(-49)*y+(-1972))^2 * (0*x+7*y+(-3))^1 +
      (703337337511/213518357500) * ((-7)*x+0*y+4)^1 * (3500*x+(-49)*y+(-1972))^1 * (0*x+7*y+(-3))^2 +
      (20138172600347/1708146860000) * ((-7)*x+0*y+4)^1 * (0*x+7*y+(-3))^3 +
      (14688556401/7323679662250000) * (3500*x+(-49)*y+(-1972))^4 +
      (181650907279/1046239951750000) * (3500*x+(-49)*y+(-1972))^3 * (0*x+7*y+(-3))^1 +
      (283564869907/85407343000000) * (3500*x+(-49)*y+(-1972))^2 * (0*x+7*y+(-3))^2 +
      (1012557096883/42703671500000) * (3500*x+(-49)*y+(-1972))^1 * (0*x+7*y+(-3))^3 +
      (708009507929/12201049000000) * (0*x+7*y+(-3))^4 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert37 (x y : ℝ) (h0 : 0 ≤ (0*x+(-7)*y+4)) (h1 : 0 ≤ (500*x+493*y+(-496))) (h2 : 0 ≤ ((-3500)*x+49*y+1972)) :
    0 ≤ (((15883/19960)*x+(561/2000)) + ((15883/19960)*y+(561/2000)) - (0*(x+y)+1))^2 + x * (0*x+0) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 := by
  have e : (((15883/19960)*x+(561/2000)) + ((15883/19960)*y+(561/2000)) - (0*(x+y)+1))^2 + x * (0*x+0) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 =
      (80577841/19600000000) * (0*x+(-7)*y+4)^4 +
      (279806837319/349300000000000) * (0*x+(-7)*y+4)^3 * (500*x+493*y+(-496))^1 +
      (4949645117/349300000000000) * (0*x+(-7)*y+4)^3 * ((-3500)*x+49*y+1972)^1 +
      (781506361499801/24900100000000000000) * (0*x+(-7)*y+4)^2 * (500*x+493*y+(-496))^2 +
      (375452591052801/87150350000000000000) * (0*x+(-7)*y+4)^2 * (500*x+493*y+(-496))^1 * ((-3500)*x+49*y+1972)^1 +
      (32466242855801/1220104900000000000000) * (0*x+(-7)*y+4)^2 * ((-3500)*x+49*y+1972)^2 +
      (140967208202429/311251250000000000000) * (0*x+(-7)*y+4)^1 * (500*x+493*y+(-496))^3 +
      (4769914496327/38906406250000000000) * (0*x+(-7)*y+4)^1 * (500*x+493*y+(-496))^2 * ((-3500)*x+49*y+1972)^1 +
      (19057485252691/2178758750000000000000) * (0*x+(-7)*y+4)^1 * (500*x+493*y+(-496))^1 * ((-3500)*x+49*y+1972)^2 +
      (74024420173/1089379375000000000000) * (0*x+(-7)*y+4)^1 * ((-3500)*x+49*y+1972)^3 +
      (34692465888521/15562562500000000000000) * (500*x+493*y+(-496))^4 +
      (7087899678181/7781281250000000000000) * (500*x+493*y+(-496))^3 * ((-3500)*x+49*y+1972)^1 +
      (1984954089349/15562562500000000000000) * (500*x+493*y+(-496))^2 * ((-3500)*x+49*y+1972)^2 +
      (181650907279/27234484375000000000000) * (500*x+493*y+(-496))^1 * ((-3500)*x+49*y+1972)^3 +
      (14688556401/190641390625000000000000) * ((-3500)*x+49*y+1972)^4 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert38 (x y : ℝ) (h0 : 0 ≤ (7*x+0*y+(-3))) (h1 : 0 ≤ (500*x+500*y+(-499))) (h2 : 0 ≤ ((-500)*x+(-493)*y+496)) :
    0 ≤ (((15883/19960)*x+(561/2000)) + ((15883/19960)*y+(561/2000)) - (0*(x+y)+1))^2 + x * (0*x+0) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 := by
  have e : (((15883/19960)*x+(561/2000)) + ((15883/19960)*y+(561/2000)) - (0*(x+y)+1))^2 + x * (0*x+0) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 =
      (2962420625/681074824388) * (7*x+0*y+(-3))^4 +
      (24748225585/3348338299208) * (7*x+0*y+(-3))^3 * (500*x+500*y+(-499))^1 +
      (23985625/3474871553) * (7*x+0*y+(-3))^3 * ((-500)*x+(-493)*y+496)^1 +
      (32466242855801/4744724413441600) * (7*x+0*y+(-3))^2 * (500*x+500*y+(-499))^2 +
      (280593933285/23438368094456) * (7*x+0*y+(-3))^2 * (500*x+500*y+(-499))^1 * ((-500)*x+(-493)*y+496)^1 +
      (1738761875/340537412194) * (7*x+0*y+(-3))^2 * ((-500)*x+(-493)*y+496)^2 +
      (74024420173/8593024510000) * (7*x+0*y+(-3))^1 * (500*x+500*y+(-499))^3 +
      (8194494633743/338908886674400) * (7*x+0*y+(-3))^1 * (500*x+500*y+(-499))^2 * ((-500)*x+(-493)*y+496)^1 +
      (75228704755/3348338299208) * (7*x+0*y+(-3))^1 * (500*x+500*y+(-499))^1 * ((-500)*x+(-493)*y+496)^2 +
      (23985625/3474871553) * (7*x+0*y+(-3))^1 * ((-500)*x+(-493)*y+496)^3 +
      (14688556401/3050262250000) * (500*x+500*y+(-499))^4 +
      (1131958406211/60151171570000) * (500*x+500*y+(-499))^3 * ((-500)*x+(-493)*y+496)^1 +
      (130672237255801/4744724413441600) * (500*x+500*y+(-499))^2 * ((-500)*x+(-493)*y+496)^2 +
      (419244579095/23438368094456) * (500*x+500*y+(-499))^1 * ((-500)*x+(-493)*y+496)^3 +
      (2962420625/681074824388) * ((-500)*x+(-493)*y+496)^4 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert39 (x y : ℝ) (h0 : 0 ≤ ((-7)*x+0*y+4)) (h1 : 0 ≤ (10451*x+(-3500)*y+(-2479))) (h2 : 0 ≤ (0*x+7*y+(-4))) :
    0 ≤ (((15883/19960)*x+(561/2000)) + ((1239/1996)*y+(761/2000)) - (0*(x+y)+1))^2 + x * (0*x+0) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 := by
  have e : (((15883/19960)*x+(561/2000)) + ((1239/1996)*y+(761/2000)) - (0*(x+y)+1))^2 + x * (0*x+0) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 =
      (14688556401/3050262250000) * ((-7)*x+0*y+4)^4 +
      (181650907279/4554041539250000) * ((-7)*x+0*y+4)^3 * (10451*x+(-3500)*y+(-2479))^1 +
      (958196937581/18216166157000) * ((-7)*x+0*y+4)^3 * (0*x+7*y+(-4))^1 +
      (283564869907/3885248010343000000) * ((-7)*x+0*y+4)^2 * (10451*x+(-3500)*y+(-2479))^2 +
      (7902040479861/54393472144802000) * ((-7)*x+0*y+4)^2 * (10451*x+(-3500)*y+(-2479))^1 * (0*x+7*y+(-4))^1 +
      (27090205491977/435147777158416) * ((-7)*x+0*y+4)^2 * (0*x+7*y+(-4))^2 +
      (1012557096883/20302363478047346500000) * ((-7)*x+0*y+4)^1 * (10451*x+(-3500)*y+(-2479))^3 +
      (5185118222743/40604726956094693000) * ((-7)*x+0*y+4)^1 * (10451*x+(-3500)*y+(-2479))^2 * (0*x+7*y+(-4))^1 +
      (32752120549277/324837815648757544) * ((-7)*x+0*y+4)^1 * (10451*x+(-3500)*y+(-2479))^1 * (0*x+7*y+(-4))^2 +
      (2007734505729625/81209453912189386) * ((-7)*x+0*y+4)^1 * (0*x+7*y+(-4))^3 +
      (708009507929/60622857345449376649000000) * (10451*x+(-3500)*y+(-2479))^4 +
      (4384589840787/121245714690898753298000) * (10451*x+(-3500)*y+(-2479))^3 * (0*x+7*y+(-4))^1 +
      (39044709829077/969965717527190026384) * (10451*x+(-3500)*y+(-2479))^2 * (0*x+7*y+(-4))^2 +
      (2300155855973375/121245714690898753298) * (10451*x+(-3500)*y+(-2479))^1 * (0*x+7*y+(-4))^3 +
      (27821663388234375/8660408192207053807) * (0*x+7*y+(-4))^4 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert40 (x y : ℝ) (h0 : 0 ≤ (0*x+(-500)*y+499)) (h1 : 0 ≤ (7*x+0*y+(-3))) (h2 : 0 ≤ ((-10451)*x+3500*y+2479)) :
    0 ≤ (((15883/19960)*x+(561/2000)) + ((1239/1996)*y+(761/2000)) - (0*(x+y)+1))^2 + x * (0*x+0) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 := by
  have e : (((15883/19960)*x+(561/2000)) + ((1239/1996)*y+(761/2000)) - (0*(x+y)+1))^2 + x * (0*x+0) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 =
      (719739263649/309300292578823350250000) * (0*x+(-500)*y+499)^4 +
      (6707378563067/414333948531578500000) * (0*x+(-500)*y+499)^3 * (7*x+0*y+(-3))^1 +
      (4986825019617/618600585157646700500000) * (0*x+(-500)*y+499)^3 * ((-10451)*x+3500*y+2479)^1 +
      (27090205491977/2220141720196000000) * (0*x+(-500)*y+499)^2 * (7*x+0*y+(-3))^2 +
      (22784487783227/1657335794126314000000) * (0*x+(-500)*y+499)^2 * (7*x+0*y+(-3))^1 * ((-10451)*x+3500*y+2479)^1 +
      (19109444296977/4948804681261173604000000) * (0*x+(-500)*y+499)^2 * ((-10451)*x+3500*y+2479)^2 +
      (16061876045837/5204618902000000) * (0*x+(-500)*y+499)^1 * (7*x+0*y+(-3))^3 +
      (42523713080211/7770496020686000000) * (0*x+(-500)*y+499)^1 * (7*x+0*y+(-3))^2 * ((-10451)*x+3500*y+2479)^1 +
      (37492472245411/11601350558884198000000) * (0*x+(-500)*y+499)^1 * (7*x+0*y+(-3))^1 * ((-10451)*x+3500*y+2479)^2 +
      (11030635211037/17320816384414107614000000) * (0*x+(-500)*y+499)^1 * ((-10451)*x+3500*y+2479)^3 +
      (1780586456847/6972028000000) * (7*x+0*y+(-3))^4 +
      (806744271211/1301154725500000) * (7*x+0*y+(-3))^3 * ((-10451)*x+3500*y+2479)^1 +
      (626317148963/1110070860098000000) * (7*x+0*y+(-3))^2 * ((-10451)*x+3500*y+2479)^2 +
      (662170436161/2900337639721049500000) * (7*x+0*y+(-3))^1 * ((-10451)*x+3500*y+2479)^3 +
      (1202291116647/34641632768828215228000000) * ((-10451)*x+3500*y+2479)^4 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert41 (x y : ℝ) (h0 : 0 ≤ ((-500)*x+0*y+499)) (h1 : 0 ≤ (1*x+(-1)*y+0)) (h2 : 0 ≤ (0*x+7*y+(-4))) :
    0 ≤ (((1239/1996)*x+(761/2000)) + ((1239/1996)*y+(761/2000)) - (0*(x+y)+1))^2 + x * (0*x+0) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 := by
  have e : (((1239/1996)*x+(761/2000)) + ((1239/1996)*y+(761/2000)) - (0*(x+y)+1))^2 + x * (0*x+0) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 =
      (34692465888521/1237201170315293401000000) * ((-500)*x+0*y+499)^4 +
      (214844902198563/2474402340630586802000) * ((-500)*x+0*y+499)^3 * (1*x+(-1)*y+0)^1 +
      (20779995774503/1237201170315293401000) * ((-500)*x+0*y+499)^3 * (0*x+7*y+(-4))^1 +
      (1913190781624773/19795218725044694416) * ((-500)*x+0*y+499)^2 * (1*x+(-1)*y+0)^2 +
      (86733043063163/2474402340630586802) * ((-500)*x+0*y+499)^2 * (1*x+(-1)*y+0)^1 * (0*x+7*y+(-4))^1 +
      (15875156971831/4948804681261173604) * ((-500)*x+0*y+499)^2 * (0*x+7*y+(-4))^2 +
      (112707636942695375/2474402340630586802) * ((-500)*x+0*y+499)^1 * (1*x+(-1)*y+0)^3 +
      (58557176840096375/2474402340630586802) * ((-500)*x+0*y+499)^1 * (1*x+(-1)*y+0)^2 * (0*x+7*y+(-4))^1 +
      (5128943438817125/1237201170315293401) * ((-500)*x+0*y+499)^1 * (1*x+(-1)*y+0)^1 * (0*x+7*y+(-4))^2 +
      (600162003500/2479361062756099) * ((-500)*x+0*y+499)^1 * (0*x+7*y+(-4))^3 +
      (9542830542164390625/1237201170315293401) * (1*x+(-1)*y+0)^4 +
      (6395163298941593750/1237201170315293401) * (1*x+(-1)*y+0)^3 * (0*x+7*y+(-4))^1 +
      (1625740970074265625/1237201170315293401) * (1*x+(-1)*y+0)^2 * (0*x+7*y+(-4))^2 +
      (369225377625000/2479361062756099) * (1*x+(-1)*y+0)^1 * (0*x+7*y+(-4))^3 +
      (31374875000/4968659444401) * (0*x+7*y+(-4))^4 := by ring
  rw [e]
  positivity

set_option maxHeartbeats 2400000 in
theorem cert42 (x y : ℝ) (h0 : 0 ≤ (0*x+(-500)*y+499)) (h1 : 0 ≤ (7*x+0*y+(-4))) (h2 : 0 ≤ ((-1)*x+1*y+0)) :
    0 ≤ (((1239/1996)*x+(761/2000)) + ((1239/1996)*y+(761/2000)) - (0*(x+y)+1))^2 + x * (0*x+0) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 := by
  have e : (((1239/1996)*x+(761/2000)) + ((1239/1996)*y+(761/2000)) - (0*(x+y)+1))^2 + x * (0*x+0) * y^2 + y * (0*y+0) * x^2 + x*y*(0*(x+y)+0)/2 - x*y/2 =
      (34692465888521/1237201170315293401000000) * (0*x+(-500)*y+499)^4 +
      (20779995774503/1237201170315293401000) * (0*x+(-500)*y+499)^3 * (7*x+0*y+(-4))^1 +
      (214844902198563/2474402340630586802000) * (0*x+(-500)*y+499)^3 * ((-1)*x+1*y+0)^1 +
      (15875156971831/4948804681261173604) * (0*x+(-500)*y+499)^2 * (7*x+0*y+(-4))^2 +
      (86733043063163/2474402340630586802) * (0*x+(-500)*y+499)^2 * (7*x+0*y+(-4))^1 * ((-1)*x+1*y+0)^1 +
      (1913190781624773/19795218725044694416) * (0*x+(-500)*y+499)^2 * ((-1)*x+1*y+0)^2 +
      (600162003500/2479361062756099) * (0*x+(-500)*y+499)^1 * (7*x+0*y+(-4))^3 +
      (5128943438817125/1237201170315293401) * (0*x+(-500)*y+499)^1 * (7*x+0*y+(-4))^2 * ((-1)*x+1*y+0)^1 +
      (58557176840096375/2474402340630586802) * (0*x+(-500)*y+499)^1 * (7*x+0*y+(-4))^1 * ((-1)*x+1*y+0)^2 +
      (112707636942695375/2474402340630586802) * (0*x+(-500)*y+499)^1 * ((-1)*x+1*y+0)^3 +
      (31374875000/4968659444401) * (7*x+0*y+(-4))^4 +
      (369225377625000/2479361062756099) * (7*x+0*y+(-4))^3 * ((-1)*x+1*y+0)^1 +
      (1625740970074265625/1237201170315293401) * (7*x+0*y+(-4))^2 * ((-1)*x+1*y+0)^2 +
      (6395163298941593750/1237201170315293401) * (7*x+0*y+(-4))^1 * ((-1)*x+1*y+0)^3 +
      (9542830542164390625/1237201170315293401) * ((-1)*x+1*y+0)^4 := by ring
  rw [e]
  positivity

end Sevenths

namespace Sevenths
set_option maxHeartbeats 1400000 in
theorem cell000 (x y : ℝ)
    (xa : 0 ≤ x) (xb : x ≤ (1/7))
    (ya : 0 ≤ y) (yb : y ≤ (1/7))
    (sa : 0 ≤ x+y) (sb : x+y ≤ (1/7)) :
    x*y/2 ≤ (g x + g y - g (x+y))^2 + b x * y^2 + b y * x^2 + x*y*c (x+y)/2 := by
  rw [(form0 x xa xb).1, (form0 y ya yb).1, (form0 (x+y) sa sb).1,
      (form0 x xa xb).2.1, (form0 y ya yb).2.1, (form0 (x+y) sa sb).2.2]
  apply sub_nonneg.mp
  by_cases h2 : 0 ≤ (1*x+(-1)*y+0)
  · exact cert0 x y (by linarith) (by linarith) (by linarith)
  · exact cert1 x y (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 1400000 in
theorem cell001 (x y : ℝ)
    (xa : 0 ≤ x) (xb : x ≤ (1/7))
    (ya : 0 ≤ y) (yb : y ≤ (1/7))
    (sa : (1/7) ≤ x+y) (sb : x+y ≤ (2/7)) :
    x*y/2 ≤ (g x + g y - g (x+y))^2 + b x * y^2 + b y * x^2 + x*y*c (x+y)/2 := by
  rw [(form0 x xa xb).1, (form0 y ya yb).1, (form1 (x+y) sa sb).1,
      (form0 x xa xb).2.1, (form0 y ya yb).2.1, (form1 (x+y) sa sb).2.2]
  apply sub_nonneg.mp
  by_cases h2 : 0 ≤ ((-1)*x+1*y+0)
  · exact cert2 x y (by linarith) (by linarith) (by linarith)
  · exact cert3 x y (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 1400000 in
theorem cell011 (x y : ℝ)
    (xa : 0 ≤ x) (xb : x ≤ (1/7))
    (ya : (1/7) ≤ y) (yb : y ≤ (2/7))
    (sa : (1/7) ≤ x+y) (sb : x+y ≤ (2/7)) :
    x*y/2 ≤ (g x + g y - g (x+y))^2 + b x * y^2 + b y * x^2 + x*y*c (x+y)/2 := by
  rw [(form0 x xa xb).1, (form1 y ya yb).1, (form1 (x+y) sa sb).1,
      (form0 x xa xb).2.1, (form1 y ya yb).2.1, (form1 (x+y) sa sb).2.2]
  apply sub_nonneg.mp
  exact cert4 x y (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 1400000 in
theorem cell012 (x y : ℝ)
    (xa : 0 ≤ x) (xb : x ≤ (1/7))
    (ya : (1/7) ≤ y) (yb : y ≤ (2/7))
    (sa : (2/7) ≤ x+y) (sb : x+y ≤ (3/7)) :
    x*y/2 ≤ (g x + g y - g (x+y))^2 + b x * y^2 + b y * x^2 + x*y*c (x+y)/2 := by
  rw [(form0 x xa xb).1, (form1 y ya yb).1, (form2 (x+y) sa sb).1,
      (form0 x xa xb).2.1, (form1 y ya yb).2.1, (form2 (x+y) sa sb).2.2]
  apply sub_nonneg.mp
  exact cert5 x y (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 1400000 in
theorem cell022 (x y : ℝ)
    (xa : 0 ≤ x) (xb : x ≤ (1/7))
    (ya : (2/7) ≤ y) (yb : y ≤ (3/7))
    (sa : (2/7) ≤ x+y) (sb : x+y ≤ (3/7)) :
    x*y/2 ≤ (g x + g y - g (x+y))^2 + b x * y^2 + b y * x^2 + x*y*c (x+y)/2 := by
  rw [(form0 x xa xb).1, (form2 y ya yb).1, (form2 (x+y) sa sb).1,
      (form0 x xa xb).2.1, (form2 y ya yb).2.1, (form2 (x+y) sa sb).2.2]
  apply sub_nonneg.mp
  exact cert6 x y (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 1400000 in
theorem cell023 (x y : ℝ)
    (xa : 0 ≤ x) (xb : x ≤ (1/7))
    (ya : (2/7) ≤ y) (yb : y ≤ (3/7))
    (sa : (3/7) ≤ x+y) (sb : x+y ≤ (4/7)) :
    x*y/2 ≤ (g x + g y - g (x+y))^2 + b x * y^2 + b y * x^2 + x*y*c (x+y)/2 := by
  rw [(form0 x xa xb).1, (form2 y ya yb).1, (form3 (x+y) sa sb).1,
      (form0 x xa xb).2.1, (form2 y ya yb).2.1, (form3 (x+y) sa sb).2.2]
  apply sub_nonneg.mp
  exact cert7 x y (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 1400000 in
theorem cell033 (x y : ℝ)
    (xa : 0 ≤ x) (xb : x ≤ (1/7))
    (ya : (3/7) ≤ y) (yb : y ≤ (4/7))
    (sa : (3/7) ≤ x+y) (sb : x+y ≤ (4/7)) :
    x*y/2 ≤ (g x + g y - g (x+y))^2 + b x * y^2 + b y * x^2 + x*y*c (x+y)/2 := by
  rw [(form0 x xa xb).1, (form3 y ya yb).1, (form3 (x+y) sa sb).1,
      (form0 x xa xb).2.1, (form3 y ya yb).2.1, (form3 (x+y) sa sb).2.2]
  apply sub_nonneg.mp
  exact cert8 x y (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 1400000 in
theorem cell034 (x y : ℝ)
    (xa : 0 ≤ x) (xb : x ≤ (1/7))
    (ya : (3/7) ≤ y) (yb : y ≤ (4/7))
    (sa : (4/7) ≤ x+y) (sb : x+y ≤ (499/500)) :
    x*y/2 ≤ (g x + g y - g (x+y))^2 + b x * y^2 + b y * x^2 + x*y*c (x+y)/2 := by
  rw [(form0 x xa xb).1, (form3 y ya yb).1, (form4 (x+y) sa sb).1,
      (form0 x xa xb).2.1, (form3 y ya yb).2.1, (form4 (x+y) sa sb).2.2]
  apply sub_nonneg.mp
  exact cert9 x y (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 1400000 in
theorem cell044 (x y : ℝ)
    (xa : 0 ≤ x) (xb : x ≤ (1/7))
    (ya : (4/7) ≤ y) (yb : y ≤ (499/500))
    (sa : (4/7) ≤ x+y) (sb : x+y ≤ (499/500)) :
    x*y/2 ≤ (g x + g y - g (x+y))^2 + b x * y^2 + b y * x^2 + x*y*c (x+y)/2 := by
  rw [(form0 x xa xb).1, (form4 y ya yb).1, (form4 (x+y) sa sb).1,
      (form0 x xa xb).2.1, (form4 y ya yb).2.1, (form4 (x+y) sa sb).2.2]
  apply sub_nonneg.mp
  by_cases h2 : 0 ≤ (6951*x+(-3500)*y+2000)
  · exact cert10 x y (by linarith) (by linarith) (by linarith)
  · exact cert11 x y (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 1400000 in
theorem cell045 (x y : ℝ)
    (xa : 0 ≤ x) (xb : x ≤ (1/7))
    (ya : (4/7) ≤ y) (yb : y ≤ (499/500))
    (sa : (499/500) ≤ x+y) (sb : x+y ≤ (499/250)) :
    x*y/2 ≤ (g x + g y - g (x+y))^2 + b x * y^2 + b y * x^2 + x*y*c (x+y)/2 := by
  rw [(form0 x xa xb).1, (form4 y ya yb).1, (form5 (x+y) sa sb).1,
      (form0 x xa xb).2.1, (form4 y ya yb).2.1, (form5 (x+y) sa sb).2.2]
  apply sub_nonneg.mp
  exact cert12 x y (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 1400000 in
theorem cell112 (x y : ℝ)
    (xa : (1/7) ≤ x) (xb : x ≤ (2/7))
    (ya : (1/7) ≤ y) (yb : y ≤ (2/7))
    (sa : (2/7) ≤ x+y) (sb : x+y ≤ (3/7)) :
    x*y/2 ≤ (g x + g y - g (x+y))^2 + b x * y^2 + b y * x^2 + x*y*c (x+y)/2 := by
  rw [(form1 x xa xb).1, (form1 y ya yb).1, (form2 (x+y) sa sb).1,
      (form1 x xa xb).2.1, (form1 y ya yb).2.1, (form2 (x+y) sa sb).2.2]
  apply sub_nonneg.mp
  by_cases h2 : 0 ≤ (1*x+(-1)*y+0)
  · exact cert13 x y (by linarith) (by linarith) (by linarith)
  · exact cert14 x y (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 1400000 in
theorem cell113 (x y : ℝ)
    (xa : (1/7) ≤ x) (xb : x ≤ (2/7))
    (ya : (1/7) ≤ y) (yb : y ≤ (2/7))
    (sa : (3/7) ≤ x+y) (sb : x+y ≤ (4/7)) :
    x*y/2 ≤ (g x + g y - g (x+y))^2 + b x * y^2 + b y * x^2 + x*y*c (x+y)/2 := by
  rw [(form1 x xa xb).1, (form1 y ya yb).1, (form3 (x+y) sa sb).1,
      (form1 x xa xb).2.1, (form1 y ya yb).2.1, (form3 (x+y) sa sb).2.2]
  apply sub_nonneg.mp
  by_cases h2 : 0 ≤ ((-1)*x+1*y+0)
  · exact cert15 x y (by linarith) (by linarith) (by linarith)
  · exact cert16 x y (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 1400000 in
theorem cell123 (x y : ℝ)
    (xa : (1/7) ≤ x) (xb : x ≤ (2/7))
    (ya : (2/7) ≤ y) (yb : y ≤ (3/7))
    (sa : (3/7) ≤ x+y) (sb : x+y ≤ (4/7)) :
    x*y/2 ≤ (g x + g y - g (x+y))^2 + b x * y^2 + b y * x^2 + x*y*c (x+y)/2 := by
  rw [(form1 x xa xb).1, (form2 y ya yb).1, (form3 (x+y) sa sb).1,
      (form1 x xa xb).2.1, (form2 y ya yb).2.1, (form3 (x+y) sa sb).2.2]
  apply sub_nonneg.mp
  exact cert17 x y (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 1400000 in
theorem cell124 (x y : ℝ)
    (xa : (1/7) ≤ x) (xb : x ≤ (2/7))
    (ya : (2/7) ≤ y) (yb : y ≤ (3/7))
    (sa : (4/7) ≤ x+y) (sb : x+y ≤ (499/500)) :
    x*y/2 ≤ (g x + g y - g (x+y))^2 + b x * y^2 + b y * x^2 + x*y*c (x+y)/2 := by
  rw [(form1 x xa xb).1, (form2 y ya yb).1, (form4 (x+y) sa sb).1,
      (form1 x xa xb).2.1, (form2 y ya yb).2.1, (form4 (x+y) sa sb).2.2]
  apply sub_nonneg.mp
  exact cert18 x y (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 1400000 in
theorem cell134 (x y : ℝ)
    (xa : (1/7) ≤ x) (xb : x ≤ (2/7))
    (ya : (3/7) ≤ y) (yb : y ≤ (4/7))
    (sa : (4/7) ≤ x+y) (sb : x+y ≤ (499/500)) :
    x*y/2 ≤ (g x + g y - g (x+y))^2 + b x * y^2 + b y * x^2 + x*y*c (x+y)/2 := by
  rw [(form1 x xa xb).1, (form3 y ya yb).1, (form4 (x+y) sa sb).1,
      (form1 x xa xb).2.1, (form3 y ya yb).2.1, (form4 (x+y) sa sb).2.2]
  apply sub_nonneg.mp
  by_cases h2 : 0 ≤ (7*x+(-7)*y+2)
  · exact cert19 x y (by linarith) (by linarith) (by linarith)
  · exact cert20 x y (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 1400000 in
theorem cell144 (x y : ℝ)
    (xa : (1/7) ≤ x) (xb : x ≤ (2/7))
    (ya : (4/7) ≤ y) (yb : y ≤ (499/500))
    (sa : (4/7) ≤ x+y) (sb : x+y ≤ (499/500)) :
    x*y/2 ≤ (g x + g y - g (x+y))^2 + b x * y^2 + b y * x^2 + x*y*c (x+y)/2 := by
  rw [(form1 x xa xb).1, (form4 y ya yb).1, (form4 (x+y) sa sb).1,
      (form1 x xa xb).2.1, (form4 y ya yb).2.1, (form4 (x+y) sa sb).2.2]
  apply sub_nonneg.mp
  by_cases h2 : 0 ≤ (3451*x+(-3500)*y+1507)
  · exact cert21 x y (by linarith) (by linarith) (by linarith)
  · exact cert22 x y (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 1400000 in
theorem cell145 (x y : ℝ)
    (xa : (1/7) ≤ x) (xb : x ≤ (2/7))
    (ya : (4/7) ≤ y) (yb : y ≤ (499/500))
    (sa : (499/500) ≤ x+y) (sb : x+y ≤ (499/250)) :
    x*y/2 ≤ (g x + g y - g (x+y))^2 + b x * y^2 + b y * x^2 + x*y*c (x+y)/2 := by
  rw [(form1 x xa xb).1, (form4 y ya yb).1, (form5 (x+y) sa sb).1,
      (form1 x xa xb).2.1, (form4 y ya yb).2.1, (form5 (x+y) sa sb).2.2]
  apply sub_nonneg.mp
  by_cases h2 : 0 ≤ (3500*x+(-3500)*y+2493)
  · exact cert23 x y (by linarith) (by linarith) (by linarith)
  · exact cert24 x y (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 1400000 in
theorem cell224 (x y : ℝ)
    (xa : (2/7) ≤ x) (xb : x ≤ (3/7))
    (ya : (2/7) ≤ y) (yb : y ≤ (3/7))
    (sa : (4/7) ≤ x+y) (sb : x+y ≤ (499/500)) :
    x*y/2 ≤ (g x + g y - g (x+y))^2 + b x * y^2 + b y * x^2 + x*y*c (x+y)/2 := by
  rw [(form2 x xa xb).1, (form2 y ya yb).1, (form4 (x+y) sa sb).1,
      (form2 x xa xb).2.1, (form2 y ya yb).2.1, (form4 (x+y) sa sb).2.2]
  apply sub_nonneg.mp
  by_cases h2 : 0 ≤ (1*x+(-1)*y+0)
  · exact cert25 x y (by linarith) (by linarith) (by linarith)
  · exact cert26 x y (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 1400000 in
theorem cell234 (x y : ℝ)
    (xa : (2/7) ≤ x) (xb : x ≤ (3/7))
    (ya : (3/7) ≤ y) (yb : y ≤ (4/7))
    (sa : (4/7) ≤ x+y) (sb : x+y ≤ (499/500)) :
    x*y/2 ≤ (g x + g y - g (x+y))^2 + b x * y^2 + b y * x^2 + x*y*c (x+y)/2 := by
  rw [(form2 x xa xb).1, (form3 y ya yb).1, (form4 (x+y) sa sb).1,
      (form2 x xa xb).2.1, (form3 y ya yb).2.1, (form4 (x+y) sa sb).2.2]
  apply sub_nonneg.mp
  by_cases h2 : 0 ≤ (3451*x+(-3500)*y+514)
  · exact cert27 x y (by linarith) (by linarith) (by linarith)
  · by_cases h4 : 0 ≤ (3500*x+(-3451)*y+479)
    · exact cert28 x y (by linarith) (by linarith) (by linarith)
    · exact cert29 x y (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 1400000 in
theorem cell235 (x y : ℝ)
    (xa : (2/7) ≤ x) (xb : x ≤ (3/7))
    (ya : (3/7) ≤ y) (yb : y ≤ (4/7))
    (sa : (499/500) ≤ x+y) (sb : x+y ≤ (499/250)) :
    x*y/2 ≤ (g x + g y - g (x+y))^2 + b x * y^2 + b y * x^2 + x*y*c (x+y)/2 := by
  rw [(form2 x xa xb).1, (form3 y ya yb).1, (form5 (x+y) sa sb).1,
      (form2 x xa xb).2.1, (form3 y ya yb).2.1, (form5 (x+y) sa sb).2.2]
  apply sub_nonneg.mp
  exact cert30 x y (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 1400000 in
theorem cell244 (x y : ℝ)
    (xa : (2/7) ≤ x) (xb : x ≤ (3/7))
    (ya : (4/7) ≤ y) (yb : y ≤ (499/500))
    (sa : (4/7) ≤ x+y) (sb : x+y ≤ (499/500)) :
    x*y/2 ≤ (g x + g y - g (x+y))^2 + b x * y^2 + b y * x^2 + x*y*c (x+y)/2 := by
  rw [(form2 x xa xb).1, (form4 y ya yb).1, (form4 (x+y) sa sb).1,
      (form2 x xa xb).2.1, (form4 y ya yb).2.1, (form4 (x+y) sa sb).2.2]
  apply sub_nonneg.mp
  exact cert31 x y (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 1400000 in
theorem cell245 (x y : ℝ)
    (xa : (2/7) ≤ x) (xb : x ≤ (3/7))
    (ya : (4/7) ≤ y) (yb : y ≤ (499/500))
    (sa : (499/500) ≤ x+y) (sb : x+y ≤ (499/250)) :
    x*y/2 ≤ (g x + g y - g (x+y))^2 + b x * y^2 + b y * x^2 + x*y*c (x+y)/2 := by
  rw [(form2 x xa xb).1, (form4 y ya yb).1, (form5 (x+y) sa sb).1,
      (form2 x xa xb).2.1, (form4 y ya yb).2.1, (form5 (x+y) sa sb).2.2]
  apply sub_nonneg.mp
  by_cases h2 : 0 ≤ ((-493)*x+(-500)*y+497)
  · exact cert32 x y (by linarith) (by linarith) (by linarith)
  · by_cases h4 : 0 ≤ (7000*x+(-3500)*y+493)
    · exact cert33 x y (by linarith) (by linarith) (by linarith)
    · exact cert34 x y (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 1400000 in
theorem cell334 (x y : ℝ)
    (xa : (3/7) ≤ x) (xb : x ≤ (4/7))
    (ya : (3/7) ≤ y) (yb : y ≤ (4/7))
    (sa : (4/7) ≤ x+y) (sb : x+y ≤ (499/500)) :
    x*y/2 ≤ (g x + g y - g (x+y))^2 + b x * y^2 + b y * x^2 + x*y*c (x+y)/2 := by
  rw [(form3 x xa xb).1, (form3 y ya yb).1, (form4 (x+y) sa sb).1,
      (form3 x xa xb).2.1, (form3 y ya yb).2.1, (form4 (x+y) sa sb).2.2]
  apply sub_nonneg.mp
  exact cert35 x y (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 1400000 in
theorem cell335 (x y : ℝ)
    (xa : (3/7) ≤ x) (xb : x ≤ (4/7))
    (ya : (3/7) ≤ y) (yb : y ≤ (4/7))
    (sa : (499/500) ≤ x+y) (sb : x+y ≤ (499/250)) :
    x*y/2 ≤ (g x + g y - g (x+y))^2 + b x * y^2 + b y * x^2 + x*y*c (x+y)/2 := by
  rw [(form3 x xa xb).1, (form3 y ya yb).1, (form5 (x+y) sa sb).1,
      (form3 x xa xb).2.1, (form3 y ya yb).2.1, (form5 (x+y) sa sb).2.2]
  apply sub_nonneg.mp
  by_cases h2 : 0 ≤ (3500*x+(-49)*y+(-1972))
  · exact cert36 x y (by linarith) (by linarith) (by linarith)
  · by_cases h4 : 0 ≤ (500*x+493*y+(-496))
    · exact cert37 x y (by linarith) (by linarith) (by linarith)
    · exact cert38 x y (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 1400000 in
theorem cell345 (x y : ℝ)
    (xa : (3/7) ≤ x) (xb : x ≤ (4/7))
    (ya : (4/7) ≤ y) (yb : y ≤ (499/500))
    (sa : (499/500) ≤ x+y) (sb : x+y ≤ (499/250)) :
    x*y/2 ≤ (g x + g y - g (x+y))^2 + b x * y^2 + b y * x^2 + x*y*c (x+y)/2 := by
  rw [(form3 x xa xb).1, (form4 y ya yb).1, (form5 (x+y) sa sb).1,
      (form3 x xa xb).2.1, (form4 y ya yb).2.1, (form5 (x+y) sa sb).2.2]
  apply sub_nonneg.mp
  by_cases h2 : 0 ≤ (10451*x+(-3500)*y+(-2479))
  · exact cert39 x y (by linarith) (by linarith) (by linarith)
  · exact cert40 x y (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 1400000 in
theorem cell445 (x y : ℝ)
    (xa : (4/7) ≤ x) (xb : x ≤ (499/500))
    (ya : (4/7) ≤ y) (yb : y ≤ (499/500))
    (sa : (499/500) ≤ x+y) (sb : x+y ≤ (499/250)) :
    x*y/2 ≤ (g x + g y - g (x+y))^2 + b x * y^2 + b y * x^2 + x*y*c (x+y)/2 := by
  rw [(form4 x xa xb).1, (form4 y ya yb).1, (form5 (x+y) sa sb).1,
      (form4 x xa xb).2.1, (form4 y ya yb).2.1, (form5 (x+y) sa sb).2.2]
  apply sub_nonneg.mp
  by_cases h2 : 0 ≤ (1*x+(-1)*y+0)
  · exact cert41 x y (by linarith) (by linarith) (by linarith)
  · exact cert42 x y (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 5000000 in
theorem weak_bound (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ r) :
    x*y/2 ≤ (g x + g y - g (x+y))^2 + b x * y^2 + b y * x^2 + x*y*c (x+y)/2 := by
  unfold r at hy
  rcases le_total (x) ((1/7) : ℝ) with hi2 | lo2
  · rcases le_total (y) ((1/7) : ℝ) with hi4 | lo4
    · rcases le_total (x+y) ((1/7) : ℝ) with hi6 | lo6
      · exact cell000 x y (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      · exact cell001 x y (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    · rcases le_total (y) ((2/7) : ℝ) with hi6 | lo6
      · rcases le_total (x+y) ((2/7) : ℝ) with hi8 | lo8
        · exact cell011 x y (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        · exact cell012 x y (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      · rcases le_total (y) ((3/7) : ℝ) with hi8 | lo8
        · rcases le_total (x+y) ((3/7) : ℝ) with hi10 | lo10
          · exact cell022 x y (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          · exact cell023 x y (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        · rcases le_total (y) ((4/7) : ℝ) with hi10 | lo10
          · rcases le_total (x+y) ((4/7) : ℝ) with hi12 | lo12
            · exact cell033 x y (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
            · exact cell034 x y (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          · rcases le_total (x+y) ((499/500) : ℝ) with hi12 | lo12
            · exact cell044 x y (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
            · exact cell045 x y (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  · rcases le_total (x) ((2/7) : ℝ) with hi4 | lo4
    · rcases le_total (y) ((2/7) : ℝ) with hi6 | lo6
      · rcases le_total (x+y) ((3/7) : ℝ) with hi8 | lo8
        · exact cell112 x y (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        · exact cell113 x y (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      · rcases le_total (y) ((3/7) : ℝ) with hi8 | lo8
        · rcases le_total (x+y) ((4/7) : ℝ) with hi10 | lo10
          · exact cell123 x y (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          · exact cell124 x y (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        · rcases le_total (y) ((4/7) : ℝ) with hi10 | lo10
          · exact cell134 x y (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          · rcases le_total (x+y) ((499/500) : ℝ) with hi12 | lo12
            · exact cell144 x y (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
            · exact cell145 x y (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    · rcases le_total (x) ((3/7) : ℝ) with hi6 | lo6
      · rcases le_total (y) ((3/7) : ℝ) with hi8 | lo8
        · exact cell224 x y (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        · rcases le_total (y) ((4/7) : ℝ) with hi10 | lo10
          · rcases le_total (x+y) ((499/500) : ℝ) with hi12 | lo12
            · exact cell234 x y (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
            · exact cell235 x y (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          · rcases le_total (x+y) ((499/500) : ℝ) with hi12 | lo12
            · exact cell244 x y (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
            · exact cell245 x y (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      · rcases le_total (x) ((4/7) : ℝ) with hi8 | lo8
        · rcases le_total (y) ((4/7) : ℝ) with hi10 | lo10
          · rcases le_total (x+y) ((499/500) : ℝ) with hi12 | lo12
            · exact cell334 x y (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
            · exact cell335 x y (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          · exact cell345 x y (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        · exact cell445 x y (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

theorem small (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ r) :
    x*y/2 ≤ (g x + g y - g (x+y))^2 + m x y + m y x + x*y*c (x+y)/2 := by
  exact (weak_bound x y hx hxy hy).trans
    (add_le_add (add_le_add (add_le_add le_rfl (m_lower x y hx (hx.trans hxy) hy))
      (m_lower y x (hx.trans hxy) hx (hxy.trans hy))) le_rfl)

end Sevenths

open Sevenths

theorem Conjectures.Goldbach.RoughSeventhsMarkedMajorant : (by
  classical
  exact
    let r : ℝ := 499 / 500
    let h := fun t : ℝ => (max (1 - t/2) 0)^2
    let g := fun t : ℝ =>
      (94 * min 1 (7*t) + 212 * min 1 (7*t/2) + 255 * min 1 (7*t/3)
       + 200 * min 1 (7*t/4) + 1239 * min 1 (t/r)) / 2000
    let u := fun t : ℝ => min 1 (max 0 (7*t))
    let b := fun t : ℝ =>
      t * (1000 - 493*u t - 325*u (t-1/7) - 182*u (t-2/7)) / 1000
    let c := fun t : ℝ =>
      (1000 - 202*u t - 205*u (t-1/7) - 304*u (t-2/7) - 289*u (t-3/7)) / 1000
    let m := fun s t : ℝ =>
      if s < 3/7 then b s * (min 1 (t/(r-s/2)))^2 else 0
    (∀ x y : ℝ, 0 ≤ x → x ≤ y → x + y = 4 →
      max (1 - h x - h y) 0 ≤ (g x)^2 + b x) ∧
    (∀ x y z : ℝ, 0 ≤ x → x ≤ y → y ≤ z → x + y + z = 4 →
      max (1 - h x - h y - h z + h (x+y) + h (x+z) + h (y+z)) 0 ≤
        (g x + g y - g (x+y))^2 + m x y + m y x + x*y*c (x+y)/2)) := by
  constructor
  · intro x y hx hxy hs
    have hx' : x ≤ 2 := by linarith
    change max (1 - Sevenths.h x - Sevenths.h y) 0 ≤ (Sevenths.g x)^2 + Sevenths.b x
    rw [hlow x hx', hhigh y (by linarith)]
    apply le_trans _ (pair x hx hx')
    exact max_le (by linarith) (by nlinarith)
  · intro x y z hx hxy hyz hs
    exact reduceThree x y z hx hxy hyz hs (pair x hx (by linarith)) (small x y hx hxy)

