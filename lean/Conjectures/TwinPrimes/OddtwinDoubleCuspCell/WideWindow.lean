import Conjectures.TwinPrimes.OddtwinSignedSieveProducts.Cusp

/-! Strict linear margins for the Gram estimates.
The lower bound on the extracted degree is allowed to vary with the rectangle.
The bounds on the two positive parts are based on the proof of Cusp.Window.margin
by xiao-qiu-qiu in OddtwinSignedSieveProducts/Cusp.lean (Apache 2.0). -/
open scoped Polynomial
open Polynomial FruitG1.Dispersion

namespace FruitG1.Wide

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
structure Window (n z Y H V c w d u v : ℝ) : Prop where
  unit : 1 ≤ d
  fine : 10000000*d ≤ n
  gap : u+40000*d ≤ v
  top : v ≤ 19*n/40
  level : z+Y = n-v
  order : z ≤ Y
  column : V = n-u
  short : V ≤ c+d
  frequency : H = n-u-v+w
  low : H+10000*d ≤ z
  cost : 0 ≤ w
  width : w ≤ d
  base : 3*z+5000*d ≤ u+v
  left : n+z+5000*d ≤ u+2*v ∨ 5*n+3*z+10000*d ≤ 7*(u+v)
  bottom : 5*n+10000*d ≤ 4*u+8*v
  cap : 9*n+z+10000*d ≤ 5*u+17*v
  cross : 5*u+7*z+10000*d ≤ n+7*v

namespace Window
variable {n z Y H V c w d u v b k : ℝ}

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem lengths (h : Window n z Y H V c w d u v) :
    1+V ≤ 2*z+Y+w ∧ z+Y+w ≤ V ∧ H+10000*d ≤ z ∧ 0 < H ∧
    z < n ∧ w < z ∧ z+H < n := by
  obtain ⟨hu,hf,hg,ht,hl,ho,hv,_,hh,hz,hw,he,ha,_,hbase,_,_⟩ := h
  refine ⟨?_,?_,hz,?_,?_,?_,?_⟩ <;> linarith

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem diagonal (h : Window n z Y H V c w d u v)
    (hj : b+k+1+V = 2*z+Y+w) (hk : k = 0 ∨ z+H ≤ 2*b+1) :
    z+Y+(V+(k+1))+H+1000*d ≤ 2*z+Y+c := by
  obtain ⟨hu,_,hg,_,hl,_,hv,hc,_,hz,_,he,_,_,_,_,_⟩ := h
  rcases hk with hk|hk <;> linarith

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem zero (h : Window n z Y H V c w d u v) (hb : 0 ≤ b) :
    2*z+2*H+Y+w+1000*d ≤ b+2*z+Y+c := by
  obtain ⟨hu,hf,hg,ht,hl,ho,hv,hc,hh,hz,hw,he,ha,_,hbase,_,_⟩ := h
  linarith

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem margin (h : Window n z Y H V c w d u v)
    (hj : b+k+1+V = 2*z+Y+w) (hk : k = 0 ∨ z+H ≤ 2*b+1) (hn : 0 ≤ k)
    (hbw : 2*b ≤ z+H) :
    max 0 (b-2*(z-H)) + max 0 ((n+1+3*k)/2-2*z) + 1000*d ≤
      2*Y+2*c-z-3*H-n := by
  obtain ⟨hu,hf,hg,ht,hl,ho,hv,hc,hh,hz,hw,he,hbase,hleft,hbottom,htop,hcross⟩ := h
  rcases le_total (b-2*(z-H)) 0 with hb | hb
  · rw [max_eq_left hb]
    rcases le_total ((n+1+3*k)/2-2*z) 0 with hx | hx
    · rw [max_eq_left hx]; linarith
    · rw [max_eq_right hx]; rcases hk with hk | hk <;> linarith
  · rw [max_eq_right hb]
    rcases le_total ((n+1+3*k)/2-2*z) 0 with hx | hx
    · rw [max_eq_left hx]; rcases hleft with hleft | hleft <;> linarith
    · rw [max_eq_right hx]; rcases hk with hk | hk <;> linarith

end Window
end FruitG1.Wide
