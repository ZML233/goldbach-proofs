import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Curve

section
/- The upper and lower sieve costs have two-point bounds on a large
   box of marked exponents. The bounds below also cover a residual
   cutoff smaller than the original z, via the extension A/s when s≤3. -/
noncomputable section
namespace L2cAlt
variable {A : ℝ} {tm tp F : ℝ → ℝ} {x y t b : ℝ}

structure Slopes (A : ℝ) (tm tp : ℝ → ℝ) : Prop where
  minus : ∀ s, 2 ≤ s → 0 ≤ tm s
  plus : ∀ s, 1 < s → 0 ≤ tp s
  first : 3 * tp 3 = A - 3
  unit : tm 2 = 1
  bound : ∀ s, 2 ≤ s → tm s ≤ 1
  mLeft : ∀ {x y}, 2 ≤ x → x ≤ y →
    (y - x) * tp (y - 1) ≤ x * tm x - y * tm y
  mRight : ∀ {x y}, 2 < x → x ≤ y →
    x * tm x - y * tm y ≤ (y - x) * tp (x - 1)
  both : ∀ {x y}, 3 ≤ x → x ≤ y →
    (y - x) * tm (y - 1) ≤ x * tp x - y * tp y ∧
    x * tp x - y * tp y ≤ (y - x) * tm (x - 1)

def upperTail (A : ℝ) (tp : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s ≤ 3 then A / s - 1 else tp s

def Chord (F : ℝ → ℝ) (x y : ℝ) : Prop :=
  F y ≤ F x ∧ ∀ t, x ≤ t → t ≤ y →
    (y - x) * F t ≤ (y - t) * F x + (t - x) * F y

private theorem secant
    (hx : 0 < x) (hxt : x ≤ t) (hty : t ≤ y)
    (ht : 0 ≤ F t) (hb : 0 ≤ b)
    (hl : (t-x)*b ≤ x*F x - t*F t)
    (hr : t*F t - y*F y ≤ (y-t)*b) :
    (y-x)*F t ≤ (y-t)*F x + (t-x)*F y := by
  have ha := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hty)
  have hc := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hxt)
  have hd := mul_le_mul_of_nonneg_left ha (show 0 ≤ y by linarith)
  have he := mul_le_mul_of_nonneg_left hc hx.le
  have hf := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hty)
    (sub_nonneg.mpr hxt)) (sub_nonneg.mpr (hxt.trans hty))) (add_nonneg hb ht)
  apply le_of_mul_le_mul_left _ (mul_pos hx (show 0 < y by linarith))
  linarith only [hd,he,hf]

variable (h : Slopes A tm tp)
include h

theorem lower_chord (hx : 2 ≤ x) (hxy : x ≤ y) : Chord tm x y := by
  constructor
  · rcases hxy.eq_or_lt with rfl|lt
    · exact le_rfl
    have hu := h.mLeft hx lt.le
    have hp := mul_nonneg (sub_nonneg.mpr lt.le) (h.plus (y-1) (by linarith))
    have he := mul_le_mul_of_nonneg_right lt.le (h.minus _ (hx.trans lt.le))
    apply le_of_mul_le_mul_left _ (by linarith : 0 < x)
    linarith
  intro t hxt hty
  rcases hxt.eq_or_lt with rfl|lt
  · simp
  exact secant (by linarith) lt.le hty (h.minus _ (hx.trans lt.le))
    (h.plus (t-1) (by linarith)) (h.mLeft hx lt.le) (h.mRight (by linarith) hty)

theorem upper_right (hx : 3 ≤ x) :
    upperTail A tp x = tp x := by
  rw [upperTail]
  split
  · obtain rfl : x = 3 := by linarith
    linarith [h.first]
  rfl

omit h in
theorem upper_left (hx : 0 < x) (hx' : x ≤ 3) :
    x * upperTail A tp x = A-x := by
  rw [upperTail,ite_eq_left hx',mul_sub,mul_div_cancel₀ _ hx.ne',mul_one]

theorem upper_nonneg (hx : 0 < x) : 0 ≤ upperTail A tp x := by
  rcases le_total 3 x with h3|h3
  · rw [upper_right h h3]
    exact h.plus _ (by linarith)
  apply nonneg_of_mul_nonneg_right _ hx
  rw [upper_left hx h3]
  linarith [h.first,h.plus 3 (by norm_num)]

def slope (tm : ℝ → ℝ) (x : ℝ) : ℝ := if x ≤ 3 then 1 else tm (x-1)

theorem slope_nonneg (x : ℝ) : 0 ≤ slope tm x := by
  rw [slope]
  split
  · norm_num
  exact h.minus _ (by linarith)

theorem upper_both (hx : 0 < x) (hxy : x ≤ y) :
    (y-x)*slope tm y ≤ x*upperTail A tp x - y*upperTail A tp y ∧
    x*upperTail A tp x - y*upperTail A tp y ≤ (y-x)*slope tm x := by
  by_cases hy : y ≤ 3
  · have hx' := hxy.trans hy
    rw [upper_left hx hx',upper_left (hx.trans_le hxy) hy,slope,slope,ite_eq_left hy,ite_eq_left hx']
    constructor <;> linarith
  by_cases hx' : x ≤ 3
  · rw [upper_left hx hx',upper_right h (le_of_not_ge hy),slope,slope,ite_eq_right hy,ite_eq_left hx']
    obtain ⟨hl,hr⟩ := h.both (x:=3) le_rfl (le_of_not_ge hy)
    rw [show (3:ℝ)-1=2 by norm_num,h.unit] at hr
    have hq := mul_le_mul_of_nonneg_left (h.bound (y-1) (by linarith))
      (sub_nonneg.mpr hx')
    constructor <;> linarith only [hl,hr,hq,h.first]
  rw [upper_right h (le_of_not_ge hx'),upper_right h (le_of_not_ge hy),slope,slope,ite_eq_right hy,ite_eq_right hx']
  exact h.both (le_of_not_ge hx') hxy

theorem upper_chord (hx : 0 < x) (hxy : x ≤ y) :
    Chord (upperTail A tp) x y := by
  constructor
  · have hu := (upper_both h hx hxy).1
    have hp := mul_nonneg (sub_nonneg.mpr hxy) (slope_nonneg h y)
    have he := mul_le_mul_of_nonneg_right hxy (upper_nonneg h (hx.trans_le hxy))
    apply le_of_mul_le_mul_left _ hx
    linarith
  intro t hxt hty
  exact secant hx hxt hty (upper_nonneg h (hx.trans_le hxt))
    (slope_nonneg h t) (upper_both h hx hxt).1 (upper_both h (hx.trans_le hxt) hty).2

end L2cAlt
end
end
