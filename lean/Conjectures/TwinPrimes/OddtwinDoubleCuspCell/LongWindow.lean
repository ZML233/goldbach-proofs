import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.WideMean

/-! Geometry of the remaining double cusp cells. This file only concerns the
two choices of dual lengths. The analytic gain for the longer choice is
specified separately in LeftGain.LeftBound. -/
open scoped Classical Polynomial
open Polynomial FruitG1.Dispersion
namespace FruitG1.Long

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 8500 in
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
  wide : 3*n+10000*d ≤ 2*u+5*v
  upper : n+7*v ≤ 5*u+7*z+10000*d

namespace Window
variable {n z Y H V c w d u v b k : ℝ}

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 8500 in
theorem lengths (h : Window n z Y H V c w d u v) :
    1+V ≤ 2*z+Y+w ∧ z+Y+w ≤ V ∧ H < z ∧ z ≤ n ∧ w < z ∧ 7*H ≤ 4*z := by
  obtain ⟨hu,hf,hg,ht,hl,ho,hv,_,hh,hz,hw,he,ha,hx⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 8500 in
theorem diagonal (h : Window n z Y H V c w d u v)
    (hj : b+k+1+V = 2*z+Y+w) (hk : k = 0 ∨ 2*z+H ≤ 3*b+2) :
    z+Y+(V+(k+1))+H+1000*d ≤ 2*z+Y+c := by
  obtain ⟨hu,_,hg,_,hl,_,hv,hc,_,hz,_,he,_,_⟩ := h
  rcases hk with hk|hk <;> linarith

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 8500 in
theorem zero (h : Window n z Y H V c w d u v) (hb : 0 ≤ b) :
    2*z+2*H+Y+w+1000*d ≤ b+2*z+Y+c := by
  obtain ⟨hu,hf,hg,ht,hl,ho,hv,hc,hh,hz,hw,he,ha,_⟩ := h
  linarith

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 8500 in
theorem margin (h : Window n z Y H V c w d u v)
    (hj : b+k+1+V = 2*z+Y+w) (hk : k = 0 ∨ 2*z+H ≤ 3*b+2)
    (hb : b ≤ 2*(z-H)) :
    max 0 (b-2*(z-H)) + max 0 ((n+1+3*k)/2-2*z) + 1000*d ≤
      2*Y+2*c-z-3*H-n := by
  obtain ⟨hu,hf,hg,ht,hl,ho,hv,hc,hh,hz,hw,he,hwide,_⟩ := h
  rw [max_eq_left (sub_nonpos.mpr hb),zero_add,←le_sub_iff_add_le,max_le_iff]
  refine ⟨?_,?_⟩
  · linarith
  · rcases hk with hk|hk <;> linarith
end Window

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 8500 in
structure Lengths (n z Y H V w b k : ℕ) : Prop where
  order : z ≤ Y
  size : z ≤ n
  pos : 0 < H
  short : H < z
  height : w < z
  low : z+Y+w ≤ V
  dual : b+k+1+V = 2*z+Y+w
  width : 3*b ≤ 2*z+H
  tame : b ≤ 2*(z-H)
  maximal : k = 0 ∨ 2*z+H ≤ 3*b+2
  freq : b < z
  mult : k < z
  relation : z+Y+w+V = n+H

variable {F : Type} [Field F] {n z Y H c : ℕ} {W T h : F[X]} {u v η r : ℝ}

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 8500 in
theorem of_cell (s : Cell n z Y H c W T h u v η r)
    (hd : 1 ≤ η*n) (he : η ≤ 1/10000000)
    (hg : u+40000*η ≤ v) (ht : v ≤ 19/40)
    (hl : 1-u-v+10001*η ≤ r) (hw : 3+10000*η ≤ 2*u+5*v)
    (hc : (n:ℝ)+7*v*n ≤ 5*u*n+7*(z:ℝ)+10000*(η*n)) :
    Window n z Y H (T.natDegree+c:ℕ) c W.natDegree (η*n) (u*n) (v*n) := by
  have hp := Nat.cast_nonneg n (α := ℝ)
  have hl' := s.two
  rw [Nat.cast_add] at hl'
  refine ⟨hd,?_,?_,?_,?_,by exact_mod_cast s.order,?_,?_,?_,?_,
    Nat.cast_nonneg _,s.width,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right he hp]
  · linarith only [mul_le_mul_of_nonneg_right hg hp]
  · linarith only [mul_le_mul_of_nonneg_right ht hp]
  · linarith only [hl']
  · linarith only [s.one]
  · rw [Nat.cast_add]; linarith only [s.height]
  · linarith only [s.frequency]
  · linarith only [s.frequency,s.width,mul_le_mul_of_nonneg_right hl hp,s.low]
  · linarith only [mul_le_mul_of_nonneg_right hw hp]
  · linarith only [hc]

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 8500 in
theorem choose_lengths (s : Cell n z Y H c W T h u v η r)
    (hw : Window n z Y H (T.natDegree+c:ℕ) c W.natDegree (η*n) (u*n) (v*n)) :
    ∃ b k, Lengths n z Y H (T.natDegree+c) W.natDegree b k := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hw.lengths
  have hpos : 1+(T.natDegree+c) ≤ 2*z+Y+W.natDegree := by exact_mod_cast h₁
  have hlow : z+Y+W.natDegree ≤ T.natDegree+c := by exact_mod_cast h₂
  have hhz : H < z := by exact_mod_cast h₃
  have hv : 7*H ≤ 4*z := by exact_mod_cast h₆
  let j := 2*z+Y+W.natDegree-(T.natDegree+c)
  let b := min (j-1) ((2*z+H)/3)
  let k := j-1-b
  refine ⟨b,k,s.order,by exact_mod_cast h₄,s.freq,hhz,by exact_mod_cast h₅,hlow,
    ?_,?_,?_,?_,?_,?_,s.rel⟩ <;> dsimp only [k,b,j] <;> omega

end FruitG1.Long
