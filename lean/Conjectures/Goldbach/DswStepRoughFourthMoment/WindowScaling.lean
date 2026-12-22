import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Linarith

section
-- WindowScaling
namespace Score5Window

def tau (a H r j : ℤ) : ℤ := min (4*H) (min (2*(a+H)-r) (max 0 (r+H-a+j)))
theorem descendant (a H R J t j i h l e : ℤ)
    (ht : t = tau a H R J) (hi : 0≤i) (hh : 0≤h) (he : 0≤e)
    (hLB : a-H+t-j ≤ 2*(a+H)-t)
    (hlo : a-H+t-j-i ≤ l) (hhi : l < a-H+t-j+i) :
    t-i-h ≤ tau a H (l-h) (j+e) := by
  have h4 : t ≤ 4*H := ht ▸ min_le_left _ _
  unfold tau
  refine le_min (by omega) (le_min (by omega) ?_)
  exact le_trans (by omega : t-i-h ≤ l-h+H-a+(j+e)) (le_max_right _ _)
theorem zero_leaf (a H t j i h l : ℤ)
    (hH : H≤a) (hlo : a-H+t-j-i ≤ l) (hz : l-h=0) :
    t ≤ j+i+h := by omega
theorem negative_leaf (a H t j i h l : ℤ)
    (hLB : a-H+t-j ≤ 2*(a+H)-t) (hhi : l < a-H+t-j+i) :
    (l-h) - 2*(a+H) < i -t-h := by omega
end Score5Window
end
