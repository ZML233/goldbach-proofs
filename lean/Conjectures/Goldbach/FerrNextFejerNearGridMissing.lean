import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/- Finite Fourier summation by an elementary geometric series.
   All frequencies passed to the last lemma lie strictly inside the
   aliasing period. Author 郎海成. -/
noncomputable section
namespace Radial
open Finset
open scoped ComplexConjugate

def e (t : ℝ) := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

theorem add (x y : ℝ) : e (x+y) = e x * e y := by
  simp only [e,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem neg (x : ℝ) : conj (e x) = e (-x) := by
  rw [e,e,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  simp

theorem real (x : ℝ) : (e x).re = Real.cos (2*Real.pi*x) :=
  Complex.exp_ofReal_mul_I_re _

theorem integer (a : ℤ) : e a = 1 := by
  rw [e]
  convert Complex.exp_int_mul_two_pi_mul_I a using 2
  push_cast
  ring

theorem geometric (m : ℕ) (x : ℝ) :
    (∑ k ∈ range m, e (x*k)) = ∑ k ∈ range m, e x ^ k := by
  refine sum_congr rfl fun k _ => ?_
  rw [e,e,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem basic (m : ℕ) (z : ℤ) (h : |z| < (m:ℤ)) :
    (∑ k ∈ range m, e ((z:ℝ)*k/m)) = if z = 0 then (m:ℂ) else 0 := by
  have hm : 0 < m := by have := abs_nonneg z; omega
  have hm' : (m:ℝ) ≠ 0 := by positivity
  by_cases hz : z=0
  · subst z
    simp [e]
  rw [ite_eq_right hz]
  have hn : e ((z:ℝ)/m) ≠ 1 := by
    intro a
    obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp a
    have he := congrArg Complex.im hn
    simp at he
    have h₁ : (z:ℝ)/m = n := by
      apply mul_left_cancel₀ (show (2:ℝ)*Real.pi ≠ 0 by positivity)
      linarith only [he]
    have h₂ : z = n * (m:ℤ) := by exact_mod_cast (div_eq_iff hm').mp h₁
    have hn0 : n ≠ 0 := by intro hh; simp [hh,hz] at h₂
    have g : (m:ℤ) ≤ |n| * m := le_mul_of_one_le_left (by positivity) (by have := abs_pos.mpr hn0; omega)
    rw [h₂,abs_mul,abs_of_nonneg (by positivity : (0:ℤ)≤m)] at h
    exact h.not_ge g
  have hpow : e ((z:ℝ)/m)^m = 1 := by
    rw [e,← Complex.exp_nat_mul]
    refine Eq.trans ?_ (integer z)
    unfold e
    congr 1
    push_cast
    field_simp
    exact div_self (by exact_mod_cast hm.ne')
  have eq (k : ℕ) : (z:ℝ)*k/m = (z:ℝ)/m*k := by ring
  simp_rw [eq]
  rw [geometric, geom_sum_eq hn, hpow, sub_self, zero_div]

end Radial
end

/- Count the pairs left in the translated box exactly. -/
noncomputable section
namespace Radial
open Finset
open scoped ComplexConjugate

theorem natDistance (x : ℤ) : (x.natAbs:ℝ) = |(x:ℝ)| := by
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

theorem wave_sum (m : ℕ) (z : ℤ) (h : |z| < (m:ℤ)) (t : ℝ) :
    (∑ k ∈ range m, (e ((z:ℝ)*k/m + t)).re) =
      if z = 0 then (m:ℝ) * Real.cos (2*Real.pi*t) else 0 := by
  simp_rw [add]
  rw [← Complex.re_sum, ← sum_mul,basic _ _ h]
  split
  · rw [← Complex.ofReal_natCast,Complex.re_ofReal_mul,real]
  · simp

theorem box (h d : ℕ) (u : ℝ) :
    (∑ i ∈ range (2*h), ∑ j ∈ range (2*h), if j = i+2*d then u else 0) =
      2*((h-d:ℕ):ℝ)*u := by
  simp_rw [sum_ite_eq',mem_range]
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  have e : (range (2*h)).filter (fun i => i+2*d < 2*h) = range (2*(h-d)) := by
    ext i
    rw [mem_filter,mem_range,mem_range]
    omega
  rw [e,card_range]
  push_cast
  rfl

theorem box_int (h : ℕ) (x : ℤ) (u : ℝ) :
    (∑ i ∈ range (2*h), ∑ j ∈ range (2*h), if 2*x + i - j = 0 then u else 0) =
      2*((h-x.natAbs:ℕ):ℝ)*u := by
  rcases le_total 0 x with hx | hx
  · rw [←box]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [show (2*x+i-j = 0) ↔ (j=i+2*x.natAbs) by omega]
  rw [sum_comm,←box]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [show (2*x+j-i = 0) ↔ (j=i+2*x.natAbs) by omega]

theorem expand (h : ℕ) (r v : ℝ) :
    ‖∑ j ∈ range (2*h), e (j*r)‖^2 * (e v).re =
      ∑ i ∈ range (2*h), ∑ j ∈ range (2*h), (e (i*r + -(j*r) + v)).re := by
  rw [←Complex.re_ofReal_mul,Complex.ofReal_pow,←Complex.mul_conj',map_sum,sum_mul_sum]
  simp only [sum_mul,Complex.re_sum, neg,add]

end Radial
end

/- Collapse the sum over grid points first. The signed shift then
   costs exactly twice the truncated radial distance. 郎海成 -/
noncomputable section
namespace Radial
open Finset

/- The symbols below follow the finite sums in the statement. -/
def m (n : ℕ) := 4*n+1
def P (n : ℕ) := (range n).filter Nat.Prime
def w (p : ℕ) := Real.log (p:ℝ)
def Z (n k : ℕ) := ∑ p ∈ P n, (w p : ℂ) * e ((2*(p:ℝ)-(n:ℝ))*(k:ℝ)/(m n:ℝ))
def D (n k : ℕ) := ((Z n k)^2).re
def K (n h k : ℕ) := ‖∑ j ∈ range (2*h), e ((j:ℝ)*(k:ℝ)/(m n:ℝ))‖^2
def A (n h : ℕ) := (∑ k ∈ range (m n), K n h k * D n k) / (2*(m n:ℝ))
def R (n d : ℕ) := ∑ p ∈ P n, ∑ q ∈ P n,
    if |(p:ℝ)+(q:ℝ)-(n:ℝ)| = (d:ℝ) then w p * w q else 0
def B (n h : ℕ) (t : ℝ) := (∑ k ∈ range (m n),
    ‖∑ j ∈ range (2*h), e ((j:ℝ)*((k:ℝ)/(m n:ℝ)+t/2))‖^2 * D n k) / (2*(m n:ℝ))

theorem packet (n h : ℕ) (x : ℤ) (bound : 2*h ≤ n) (hx : |x| ≤ (n:ℤ)) (t : ℝ) :
    (∑ k ∈ range (m n),
      ‖∑ j ∈ range (2*h), e ((j:ℝ)*((k:ℝ)/(m n:ℝ)+t/2))‖^2 *
      (e (2*(x:ℝ)*k/(m n))).re) =
    2*((h-x.natAbs:ℕ):ℝ)*((m n:ℝ) * Real.cos (2*Real.pi*(x.natAbs:ℝ)*t)) := by
  simp_rw [expand]
  rw [sum_comm,←box_int]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  let z : ℤ := 2*x + i - j
  have hz : |z| < (m n:ℤ) := by
    rw [abs_lt]
    rw [abs_le] at hx
    unfold z m
    omega
  have eq (k : ℕ) :
      (i:ℝ)*(k/(m n:ℝ)+t/2) + -(j*(k/(m n:ℝ)+t/2)) + 2*x*k/(m n) =
        (z:ℝ)*k/(m n) + ((i:ℝ)-j)*t/2 := by
    unfold z
    push_cast
    ring
  simp_rw [eq]
  rw [wave_sum _ _ hz]
  unfold z
  split
  · rename_i h0
    have he : (2:ℝ)*x+i-j=0 := by exact_mod_cast h0
    rw [natDistance]
    rcases le_total 0 (x:ℝ) with h | h
    · rw [abs_of_nonneg h,←Real.cos_neg (2*Real.pi*↑x*t)]
      congr 2
      linear_combination (Real.pi*t)*he
    · rw [abs_of_nonpos h]
      congr 2
      linear_combination (Real.pi*t)*he
  · rfl

theorem nz (n p q : ℕ) (a : p ∈ P n) (b : q ∈ P n) :
    |(p:ℤ)+q-n| ≤ (n:ℤ) := by
  have hp := mem_range.mp (mem_filter.mp a).1
  have hq := mem_range.mp (mem_filter.mp b).1
  rw [abs_le]
  omega

theorem expandD (n k : ℕ) :
    D n k = ∑ p ∈ P n, ∑ q ∈ P n, w p * w q *
      (e (2*((((p:ℤ)+q-n):ℤ):ℝ)*k/(m n))).re := by
  unfold D Z
  rw [sq,sum_mul_sum]
  simp only [Complex.re_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [mul_mul_mul_comm,←Complex.ofReal_mul,Complex.re_ofReal_mul,← add]
  have e1 : (2*(p:ℝ)-n)*k/(m n)+(2*(q:ℝ)-n)*k/(m n) =
      2*((((p:ℤ)+q-n):ℤ):ℝ)*k/(m n) := by push_cast; ring
  rw [e1]

end Radial
end

/- Compute the rotated radial law including h=0 before taking any
   differences or summing over additional grids. 郎海成 -/
noncomputable section
namespace Radial
open Finset

theorem nonneg (n d : ℕ) : 0 ≤ R n d := by
  apply sum_nonneg
  intro p _
  apply sum_nonneg
  intro q _
  split
  · exact mul_nonneg (Real.log_natCast_nonneg p) (Real.log_natCast_nonneg q)
  · exact le_rfl

theorem one_pair (n h p q : ℕ) (hp : p ∈ P n) (hq : q ∈ P n) (b : 2*h ≤ n) (t : ℝ) :
    (∑ k ∈ range (m n),
      ‖∑ j ∈ range (2*h), e ((j:ℝ)*((k:ℝ)/(m n:ℝ)+t/2))‖^2 *
      (w p * w q * (e (2*((((p:ℤ)+q-n):ℤ):ℝ)*k/(m n))).re)) =
    ∑ d ∈ range h, ((h:ℝ)-(d:ℝ)) *
      (if |(p:ℝ)+q-n| = (d:ℝ) then w p * w q else 0) *
        Real.cos (2*Real.pi*(d:ℝ)*t) * (2*(m n:ℝ)) := by
  let x := (p:ℤ)+q-n
  have he (d : ℕ) : |(p:ℝ)+q-n| = (d:ℝ) ↔ d = x.natAbs := by
    have h : |(p:ℝ)+q-n| = (x.natAbs:ℝ) := by
      rw [natDistance]
      unfold x
      push_cast
      rfl
    rw [h,Nat.cast_inj,eq_comm]
  simp_rw [mul_left_comm _ (w p * w q) _,he]
  rw [← mul_sum,packet _ _ _ b (nz _ _ _ hp hq)]
  simp only [mul_ite,ite_mul,mul_zero,zero_mul,sum_ite_eq',mem_range]
  by_cases hx : x.natAbs < h
  · rw [ite_eq_left hx,Nat.cast_sub (show ((p:ℤ)+q-n).natAbs ≤ h from hx.le)]
    unfold x
    ring
  · rw [ite_eq_right hx,Nat.sub_eq_zero_of_le (le_of_not_gt hx)]
    simp

theorem rotated {n h : ℕ} (bound : 2*h ≤ n) (t : ℝ) :
    B n h t = ∑ d ∈ range h, ((h:ℝ)-(d:ℝ))*R n d*Real.cos (2*Real.pi*(d:ℝ)*t) := by
  have hn : (m n:ℝ) ≠ 0 := by unfold m; positivity
  rw [B,div_eq_iff (by positivity)]
  simp only [expandD,R,mul_sum,sum_mul]
  rw [sum_comm,sum_comm (s:=range h)]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_comm,sum_comm (s:=range h)]
  exact sum_congr rfl fun q hq => one_pair n h p q hp hq bound t

theorem zero (n h : ℕ) : B n h 0 = A n h := by
  unfold B A K
  simp only [zero_div,add_zero,← mul_div_assoc]

theorem radial {n h : ℕ} (bound : 2*h ≤ n) :
    A n h = ∑ d ∈ range h, ((h:ℝ)-(d:ℝ))*R n d := by
  rw [←zero,rotated bound]
  simp

end Radial
end

noncomputable section
namespace Radial
open Finset

theorem cosine {d L : ℕ} (hd : d < L) :
    (∑ a ∈ range L, Real.cos (2*Real.pi*(d:ℝ)*((a:ℝ)/L))) =
      if d = 0 then (L:ℝ) else 0 := by
  have g := wave_sum L d (by
    rw [abs_of_nonneg (by positivity : (0:ℤ)≤d)]
    exact_mod_cast hd) 0
  simp only [real,add_zero,Int.cast_natCast,mul_zero,Real.cos_zero,mul_one,Nat.cast_eq_zero] at g
  rw [← g]
  refine sum_congr rfl fun a _ => ?_
  congr 1
  ring

theorem grid {n h L : ℕ} (hp : 1 ≤ h) (bound : 2*h ≤ n) (size : h ≤ L) :
    (∑ a ∈ range L, B n h ((a:ℝ)/(L:ℝ))) = (L:ℝ)*(h:ℝ)*R n 0 := by
  simp_rw [rotated bound]
  rw [sum_comm]
  calc
    _ = ∑ d ∈ range h, if d = 0 then (h:ℝ)*R n d*(L:ℝ) else 0 := by
      refine sum_congr rfl fun d hd => ?_
      rw [←mul_sum,cosine ((mem_range.mp hd).trans_le size)]
      by_cases h : d=0 <;> simp [h]
    _ = _ := by
      rw [sum_ite_eq',ite_eq_left (mem_range.mpr hp)]
      ring

end Radial
end

-- Author: 郎海成
namespace GridNear166
open Finset Radial

private theorem angle {a d h L : ℕ} (hd : d < h) (ha : 6*h*a ≤ L) (hL : 0 < L) :
    (1 : ℝ) / 2 ≤ Real.cos (2 * Real.pi * (d : ℝ) * ((a : ℝ) / L)) := by
  have hda : 6 * d * a ≤ L :=
    (Nat.mul_le_mul_right a (Nat.mul_le_mul_left 6 hd.le)).trans ha
  have hda' : 6 * (d : ℝ) * (a : ℝ) ≤ (L : ℝ) := by exact_mod_cast hda
  have hL' : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  rw [← Real.cos_pi_div_three]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    (div_le_self Real.pi_pos.le (by norm_num)) ?_
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hL').mpr
  calc
    _ = Real.pi / 3 * (6 * (d : ℝ) * (a : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hda' (by positivity)

private theorem near {n h L a : ℕ} (hb : 2*h ≤ n) (ha : 6*h*a ≤ L) (hL : 0 < L) :
    A n h ≤ 2 * B n h ((a : ℝ) / L) := by
  rw [radial hb, rotated hb, mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hd' := mem_range.mp hd
  have hw := mul_nonneg (sub_nonneg.mpr (show (d : ℝ) ≤ (h : ℝ) from Nat.cast_le.mpr hd'.le))
    (Radial.nonneg n d)
  calc
    _ = 2 * (((h : ℝ) - d) * R n d * (1 / 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (angle hd' ha hL) hw)
      zero_le_two

private theorem bound {n h L : ℕ} (hp : 1 ≤ h) (hb : 2*h ≤ n) (hl : h ≤ L)
    (hmiss : R n 0 = 0) :
    let E := (range L).filter (fun a => 6*h*a ≤ L)
    (E.card : ℝ) * A n h ≤ 2 * ∑ a ∈ range L \ E, max 0 (-B n h ((a : ℝ) / L)) := by
  intro E
  let F (a : ℕ) := B n h ((a : ℝ) / L)
  have hsub : E ⊆ range L := filter_subset _ _
  have hs := grid hp hb hl
  rw [hmiss, mul_zero] at hs
  change (∑ a ∈ range L, F a) = 0 at hs
  rw [← sum_sdiff hsub] at hs
  have hbal : (∑ a ∈ E, F a) = ∑ a ∈ range L \ E, -F a := by
    rw [sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_right hs
  calc
    _ = ∑ _a ∈ E, A n h := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ E, 2 * F a :=
      sum_le_sum fun a ha => near hb (mem_filter.mp ha).2 (hp.trans hl)
    _ = 2 * ∑ a ∈ range L \ E, -F a := by rw [← mul_sum, hbal]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => le_max_right _ _) zero_le_two

end GridNear166

theorem Conjectures.Goldbach.FerrNextFejerNearGridMissing : (by
  classical
  exact ∀ n : ℕ, 4 ≤ n → Even n →
    let m := 4*n+1
    let J := Finset.range m
    let P := (Finset.range n).filter Nat.Prime
    let w := fun p : ℕ => Real.log (p:ℝ)
    let e := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let Z := fun k : ℕ => ∑ p ∈ P, (w p : ℂ) * e ((2*(p:ℝ)-(n:ℝ))*(k:ℝ)/(m:ℝ))
    let D := fun k : ℕ => ((Z k)^2).re
    let K := fun (h k : ℕ) => ‖∑ j ∈ Finset.range (2*h), e ((j:ℝ)*(k:ℝ)/(m:ℝ))‖^2
    let A := fun h : ℕ => (∑ k ∈ J, K h k * D k) / (2*(m:ℝ))
    let R := fun d : ℕ => ∑ p ∈ P, ∑ q ∈ P, if |(p:ℝ)+(q:ℝ)-(n:ℝ)| = (d:ℝ) then w p * w q else 0
    let B := fun (h : ℕ) (t : ℝ) => (∑ k ∈ J, ‖∑ j ∈ Finset.range (2*h), e ((j:ℝ)*((k:ℝ)/(m:ℝ)+t/2))‖^2 * D k) / (2*(m:ℝ))
    ∀ h L : ℕ, 1 ≤ h → 2*h ≤ n → h ≤ L → R 0 = 0 →
    let E := (Finset.range L).filter (fun a => 6*h*a ≤ L)
    ((E.card:ℝ)*A h) ≤ 2*∑ a ∈ (Finset.range L) \ E, max 0 (-B h ((a:ℝ)/(L:ℝ)))) := by
  classical
  intro n _ _ m J P w e Z D K A R B h L hp hb hl hmiss
  exact GridNear166.bound hp hb hl hmiss
