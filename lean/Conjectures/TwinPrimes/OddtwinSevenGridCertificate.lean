import Mathlib

open Finset
namespace TwinCert63

def scale : ℕ := 10000000
def prec : ℕ := 100000000000000000000000
def bot (i : ℕ) := max 2400 ((i+7203)/4-1)
def cap (b i : ℕ) := min (min i ((21600-5*i)/2))
  (min ((b*(i+1)-7200)/(b-2)) (max ((64800-8*i)/14) (21600-6*i)))
def hi (b i : ℕ) := 1+cap b i

def peak (b x : ℕ) :=
  min (min (120*b*(4*x-14400)) (24*b*(43200-2*x)))
    (max (15*b*(129600-14*x)) (20*b*(43200-x)))
def slit (b x : ℕ) := max (2628*(480*b)) (peak b x + 120*b*x + 120*(14400-2*x))
def stair (b c k i : ℕ) :=
  if 2699 ≤ i then scale else
  let x := 2*i+1
  let m := slit b x
  let w := 7200*(480*b)
  let den := 14400*(m-2400*(480*b))
  (scale*den+scale*x*m+k*14400*w-c*(x*w+14400*m))/den

def corner (c k s t u v : ℕ) :=
  let p := scale*u*v + k*51840000 + scale*7200*((v-2400)+(u-2400))
  let q := 7200*(c*(u+v)+t*(v-2400)+s*(u-2400))
  (p-q)+(q-p)
def total (b c k i j : ℕ) :=
  let s := stair b c k i
  let t := stair b c k j
  let w := corner c k s t
  (w j i+w j (i+1))+(w (j+1) i + w (j+1) (i+1))
def up (i d : ℕ) := if i+1 ≤ 2*d then 1 else if 71*i ≤ 125*d then 1 else 71
def dn (i d : ℕ) := if i+1 ≤ 2*d then i else if 71*i ≤ 125*d then i else 125*d
def num (b c k i j : ℕ) := 426*total b c k i j*up i (7198-2*j)*up j (7198-2*i)*prec
def den (i j : ℕ) := 125*scale*dn i (7198-2*j)*dn j (7198-2*i)*(7198-2*j)^2*
  (if i=j then 2 else 1)
def term (b c k i j : ℕ) := (num b c k i j + den i j - 1) / den i j
def acc (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => acc f a n + f (a+n)
def row (b c k i : ℕ) := acc (term b c k i) (bot i) (hi b i-bot i)

lemma acc_range (f : ℕ → ℕ) (a n : ℕ) :
    acc f a n = ∑ j ∈ range n, f (a+j) := by
  induction n with
  | zero => simp [acc]
  | succ k ih => rw [acc,ih,sum_range_succ]

lemma acc_Ico (f : ℕ → ℕ) (a b : ℕ) :
    ∑ j ∈ Ico a b, f j = acc f a (b-a) := by
  rw [sum_Ico_eq_sum_range,acc_range]

lemma combine {f : ℕ → ℕ} {a n m x y : ℕ} (h : acc f a n = x)
    (g : acc f (a+n) m = y) : acc f a (n+m) = x+y := by
  rw [← h,← g,acc_range,acc_range,acc_range,sum_range_add]
  simp [add_assoc]

end TwinCert63
open Finset
namespace TwinCert63
noncomputable section
def rho (i d : ℕ) : ℝ := if i+1 ≤ 2*d then 1/(i:ℝ) else max (1/(i:ℝ)) (71/(125*(d:ℝ)))

lemma rho_eq {i d : ℕ} (hi : 0 < i) (hd : 0 < d) :
    rho i d = (up i d:ℝ)/(dn i d:ℝ) ∧ 0 < dn i d := by
  unfold rho up dn
  split
  · simp [hi]
  split
  · rename_i h
    have he : (71:ℝ)/(125*d) ≤ 1/i := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact_mod_cast h
    rw [max_eq_left he];simp [hi]
  · rename_i h
    have he : (1:ℝ)/i ≤ 71/(125*d) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact_mod_cast le_of_not_ge h
    rw [max_eq_right he];simp [hd]

def ink (c k : ℕ) (S : ℕ → ℝ) (i j : ℕ) (a b : ℕ) :=
  let u := ((j:ℝ)+a)/7200
  let v := ((i:ℝ)+b)/7200
  let C := (c:ℝ)/10000000
  |(u-C)*(v-C)-S j*(v-1/3)-S i*(u-1/3)-(C^2-(k:ℝ)/10000000)|

lemma corner_eq (c k s t i j a b : ℕ) (S : ℕ → ℝ)
    (hi : 2400 ≤ i) (hj : 2400 ≤ j)
    (hs : S i = ((s:ℝ)-scale)/scale) (ht : S j = ((t:ℝ)-scale)/scale) :
    ink c k S i j a b = (corner c k s t (j+a) (i+b) : ℝ)/(scale*51840000) := by
  have aux (x y : ℕ) : (((x-y)+(y-x) : ℕ):ℝ) = |(x:ℝ)-y| := by
    rcases le_total x y with h|h
    · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  unfold ink corner
  dsimp only
  rw [hs,ht,aux,← abs_of_pos (by norm_num [scale] : 0 < (scale:ℝ)*51840000),← abs_div]
  congr 1
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 2400 ≤ i+b),
    Nat.cast_sub (by omega : 2400 ≤ j+a),Nat.cast_ofNat,scale]
  ring

end
end TwinCert63

open Finset
namespace TwinCert63
noncomputable section
def cell (c k : ℕ) (S : ℕ → ℝ) (i j : ℕ) : ℝ :=
  let A := 7200-2*(j+1)
  let B := 7200-2*(i+1)
  let corners := ∑ a ∈ range 2, ∑ b ∈ range 2, ink c k S i j a b
  6*(71/125)*7200^2 * corners * rho i A * rho j B / ((A:ℝ)^2 * (if i=j then 2 else 1))

lemma rounded (n d : ℕ) (hd : 0 < d) :
    (n:ℝ)/(d:ℝ) ≤ (((n+d-1)/d:ℕ):ℝ) := by
  rw [div_le_iff₀ (by positivity)]
  have h := Nat.lt_div_mul_add (a := n+d-1) hd
  exact_mod_cast (show n ≤ (n+d-1)/d*d by omega)

lemma cell_le (b c k i j : ℕ) (S : ℕ → ℝ) (hi : 2400 ≤ i) (hi' : i < 3420)
    (hj : 2400 ≤ j) (hj' : j < 3420)
    (hs : S i = ((stair b c k i:ℝ)-scale)/scale)
    (ht : S j = ((stair b c k j:ℝ)-scale)/scale) :
    cell c k S i j ≤ (term b c k i j:ℝ) / prec := by
  let A := 7198-2*j
  let B := 7198-2*i
  have ha : 0 < A := by unfold A; omega
  have hb : 0 < B := by unfold B; omega
  obtain ⟨ei,di⟩ := rho_eq (i:=i) (by omega) ha
  obtain ⟨ej,dj⟩ := rho_eq (i:=j) (by omega) hb
  have hd : 0 < den i j := by
    change 0 < 125*scale*dn i A*dn j B*A^2*(if i=j then 2 else 1)
    unfold scale
    split <;> positivity
  have cc : (∑ a ∈ range 2, ∑ r ∈ range 2, ink c k S i j a r) =
      (total b c k i j:ℝ)/(scale*51840000) := by
    simp only [sum_range_succ,sum_range_zero,zero_add,corner_eq c k _ _ i j _ _ S hi hj hs ht]
    simp only [total,Nat.cast_add,add_zero,← add_div]
  refine le_trans (b := (num b c k i j:ℝ)/den i j/prec) ?_
    (div_le_div_of_nonneg_right (rounded _ _ hd) (Nat.cast_nonneg _))
  unfold cell
  dsimp only
  rw [show 7200-2*(j+1) = A by unfold A; omega,show 7200-2*(i+1) = B by unfold B;omega,cc,ei,ej]
  apply le_of_eq
  change _ = (↑(426*total b c k i j*up i A*up j B*prec : ℕ):ℝ)/
    (↑(125*scale*dn i A*dn j B*A^2*(if i=j then 2 else 1):ℕ):ℝ) / prec
  have pr : (prec:ℝ) ≠ 0 := by norm_num [prec]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ite,Nat.cast_one,Nat.cast_ofNat]
  rw [mul_div_assoc,div_right_comm _ _ (prec:ℝ),mul_div_cancel_right₀ _ pr]
  ring

end
end TwinCert63

open Finset
namespace TwinCert63
noncomputable section
open scoped Classical

def keep (b i j : ℕ) : Prop :=
  i+7200 ≤ 4*(j+1) ∧ 5*i+2*j ≤ 3*7200 ∧ 7200+(b-2)*j ≤ b*(i+1) ∧
    (14*j+8*i ≤ 9*7200 ∨ j+6*i ≤ 3*7200)
def band := Ico 2400 3420
def live (b : ℕ) := ((band ×ˢ band).filter (fun p => p.2 ≤ p.1)).filter fun p => keep b p.1 p.2

lemma rect (b i j : ℕ) (hb : b=5 ∨ b=7) (hi : i ∈ band) :
    j ∈ Ico (bot i) (TwinCert63.hi b i) ↔ j ∈ band ∧ j ≤ i ∧ keep b i j := by
  rw [band,mem_Ico] at hi
  rw [mem_Ico,band,mem_Ico]
  unfold bot TwinCert63.hi cap keep
  rcases hb with rfl|rfl <;> norm_num <;> omega

lemma rectsum (b : ℕ) (hb : b=5 ∨ b=7) (f : ℕ → ℕ → ℝ) :
    (∑ p ∈ live b, f p.1 p.2) = ∑ i ∈ band, ∑ j ∈ Ico (bot i) (hi b i), f i j := by
  unfold live
  rw [filter_filter,sum_filter,sum_product]
  refine sum_congr rfl fun i h => ?_
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext j
  rw [mem_filter,rect b i j hb h]

lemma grid_le (b c k L : ℕ) (S : ℕ → ℝ) (hb : b=5 ∨ b=7)
    (hs : ∀ i ∈ band, S i = ((stair b c k i:ℝ)-scale)/scale)
    (hv : acc (row b c k) 2400 1020 = L) :
    (∑ p ∈ live b, cell c k S p.1 p.2) ≤ (L:ℝ)/prec := by
  rw [rectsum _ hb]
  have sum : (∑ i ∈ band, ∑ j ∈ Ico (bot i) (hi b i), term b c k i j) = L := by
    simp only [acc_Ico]
    change (∑ i ∈ Ico 2400 3420, row b c k i) = L
    rw [acc_Ico]
    exact hv
  rw [← sum]
  simp only [Nat.cast_sum,sum_div]
  refine sum_le_sum fun i hi' => sum_le_sum fun j hj' => ?_
  have h := ((rect b i j hb hi').mp hj').1
  exact cell_le b c k i j S (mem_Ico.mp hi').1 (mem_Ico.mp hi').2
    (mem_Ico.mp h).1 (mem_Ico.mp h).2 (hs i hi') (hs j h)

end
end TwinCert63

open Finset
namespace TwinCert63
noncomputable section
def top (t : ℝ) := min (min (4*t-1) ((3-2*t)/5)) (max ((9-14*t)/8) ((3-t)/6))
def mid (t : ℝ) (b : ℕ) := max (365/1000) ((top t+t+(1-2*t)/b)/2)
def height (b c k i : ℕ) : ℝ :=
  let t := ((i:ℝ)+1/2)/7200
  let m := mid t b
  let C := (c:ℝ)/10000000
  10^7 * ((t-C)*(m-C)-(C^2-(k:ℝ)/10000000))/(m-1/3)
def step (b c k i : ℕ) : ℝ :=
  if 8*(i+1) ≥ 3*7200 then 0 else (⌊height b c k i⌋:ℝ)/10^7

lemma peak_eq (b x : ℕ) (h : 4801 ≤ x) (h' : x ≤ 5399) :
    (peak b x : ℝ) = (14400*(120*b:ℝ)) * top ((x:ℝ)/14400) := by
  have hh : 0 ≤ (14400*(120*b:ℝ)) := by positivity
  rw [peak,top,Nat.cast_min,Nat.cast_min,Nat.cast_max,mul_min_of_nonneg _ _ hh,
    mul_min_of_nonneg _ _ hh,mul_max_of_nonneg _ _ hh]
  push_cast [Nat.cast_sub (by omega : 14400 ≤ 4*x),Nat.cast_sub (by omega : 2*x ≤ 43200),
    Nat.cast_sub (by omega : 14*x ≤ 129600),Nat.cast_sub (by omega : x ≤ 43200)]
  congr 2 <;> ring

lemma slit_eq (b i : ℕ) (hb : 0 < b) (h : 2400 ≤ i) (h' : i < 2699) :
    (slit b (2*i+1) : ℝ) = (7200*(480*b:ℝ)) * mid (((i:ℝ)+1/2)/7200) b := by
  have hh : 0 ≤ (7200*(480*b:ℝ)) := by positivity
  have e : ((i:ℝ)+1/2)/7200 = (((2*i+1:ℕ):ℝ)/14400) := by push_cast;ring
  rw [slit,Nat.cast_max,mid,mul_max_of_nonneg _ _ hh,e]
  congr 1
  · push_cast;ring
  rw [Nat.cast_add,Nat.cast_add,peak_eq b _ (by omega) (by omega)]
  push_cast [Nat.cast_sub (by omega : 2*(2*i+1) ≤ 14400)]
  field_simp
  ring

lemma stair_floor (r : ℝ) (x y d : ℕ) (hd : 0 < d)
    (hr : 0 ≤ r + scale) (eq : (x:ℝ) - y = (r+scale)*d) :
    (⌊r⌋:ℝ) = (((x-y)/d:ℕ):ℝ) - scale := by
  have hy : y ≤ x := by exact_mod_cast (sub_nonneg.mp (eq.ge.trans' (mul_nonneg hr (Nat.cast_nonneg d))))
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  let z := (x-y)/d
  have hz : ⌊r+(scale:ℝ)⌋ = (z:ℤ) := by
    apply Int.floor_eq_iff.mpr
    rw [Int.cast_natCast]
    constructor
    · apply le_of_mul_le_mul_right _ hd'
      rw [← eq,← Nat.cast_sub hy]
      exact_mod_cast Nat.div_mul_le_self (x-y) d
    apply lt_of_mul_lt_mul_right _ hd'.le
    rw [← eq,← Nat.cast_sub hy,mul_comm (_ + 1)]
    exact_mod_cast Nat.lt_mul_div_succ (x-y) hd
  rw [Int.floor_add_natCast] at hz
  rw [eq_sub_of_add_eq hz]
  push_cast
  rfl

lemma height_pos (b c k i : ℕ) (hc : c ≤ 3800000) (hk : 1400000 ≤ k)
    (hi : 2400 ≤ i) (h : i < 2699) :
    0 ≤ height b c k i + (scale:ℝ) := by
  let t := ((i:ℝ)+1/2)/7200
  let m := mid t b
  have ht : 1/3 ≤ t := by unfold t; linarith [(show (2400:ℝ) ≤ i by exact_mod_cast hi)]
  have ht' : t ≤ 3/8 := by unfold t; linarith [(show (i:ℝ) < 2699 by exact_mod_cast h)]
  have hm : 365/1000 ≤ m := le_max_left _ _
  have hp : 0 < m-1/3 := by linarith
  have hc' : (c:ℝ) ≤ 3800000 := by exact_mod_cast hc
  have hk' : (1400000:ℝ) ≤ k := by exact_mod_cast hk
  have cp := mul_le_mul_of_nonneg_right hc' (show 0 ≤ m+t by linarith)
  have low := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hm)
  change 0 ≤ 10^7 * ((t-c/10000000)*(m-c/10000000)-(((c:ℝ)/10000000)^2-k/10000000))/(m-1/3)
    + ((10000000:ℕ):ℝ)
  push_cast
  rw [← neg_le_iff_add_nonneg,le_div_iff₀ hp]
  linarith only [cp,low,ht',hm,hk']

lemma stair_eq (b c k i : ℕ) (hb : 0 < b) (hc : c ≤ 3800000) (hk : 1400000 ≤ k)
    (hi : 2400 ≤ i) :
    step b c k i = ((stair b c k i:ℝ)-scale)/scale := by
  by_cases h : 2699 ≤ i
  · simp [stair,step,h,show 3*7200 ≤ 8*(i+1) by omega]
  rw [step,ite_eq_right (show ¬8*(i+1) ≥ 3*7200 by omega),stair,ite_eq_right h]
  dsimp only
  have hmin : 2628*(480*b) ≤ slit b (2*i+1) := le_max_left _ _
  have hd : 0 < 14400*(slit b (2*i+1)-2400*(480*b)) := by omega
  have hu := lt_of_not_ge h
  congr 1
  · refine stair_floor _ _ _ _ hd (height_pos b c k i hc hk hi hu) ?_
    have hh : 0 < mid (((i:ℝ)+1/2)/7200) b - 1/3 :=
      sub_pos.mpr (lt_of_lt_of_le (by norm_num : (1:ℝ)/3 < 365/1000) (le_max_left _ _))
    unfold height scale
    dsimp only
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 2400*(480*b) ≤ slit b (2*i+1)),
      Nat.cast_ofNat,Nat.cast_one,slit_eq b i hb hi hu]
    generalize mid (((i:ℝ)+1/2)/7200) b = z at hh ⊢
    have hne : (3:ℝ)*z-1 ≠ 0 := by linarith
    field_simp [show z * 3 - 1 ≠ 0 by linarith, hne, hh.ne']
    ring
  · norm_num [scale]

end
end TwinCert63

namespace TwinCert63
set_option maxRecDepth 20000 in
private theorem aggregate (f : ℕ → ℕ)
    (c2400 : acc f 2400 100 = 0)
    (c2500 : acc f 2500 100 = 0)
    (c2600 : acc f 2600 100 = 0)
    (c2700 : acc f 2700 100 = 0)
    (c2800 : acc f 2800 10 = 0)
    (c2810 : acc f 2810 10 = 137436233003873)
    (c2820 : acc f 2820 10 = 4525574609499569)
    (c2830 : acc f 2830 10 = 16653119510939194)
    (c2840 : acc f 2840 10 = 34029895813919474)
    (c2850 : acc f 2850 10 = 54228004975142772)
    (c2860 : acc f 2860 10 = 75191962943312099)
    (c2870 : acc f 2870 10 = 95145898772686104)
    (c2880 : acc f 2880 10 = 112527301523123696)
    (c2890 : acc f 2890 10 = 125923295622470586)
    (c2900 : acc f 2900 10 = 133387248500991928)
    (c2910 : acc f 2910 10 = 133188607912940311)
    (c2920 : acc f 2920 10 = 125922175810343548)
    (c2930 : acc f 2930 10 = 117635366638386847)
    (c2940 : acc f 2940 10 = 121077369262582433)
    (c2950 : acc f 2950 10 = 155196041442799932)
    (c2960 : acc f 2960 10 = 339053993175109345)
    (c2970 : acc f 2970 10 = 535717337835526742)
    (c2980 : acc f 2980 10 = 708900630290310619)
    (c2990 : acc f 2990 10 = 852087291298152819)
    (c3000 : acc f 3000 10 = 957086362345133918)
    (c3010 : acc f 3010 10 = 1014595697745999572)
    (c3020 : acc f 3020 10 = 1028762016274479082)
    (c3030 : acc f 3030 10 = 1084544116559635463)
    (c3040 : acc f 3040 10 = 1227230564919308626)
    (c3050 : acc f 3050 10 = 1481201573039069612)
    (c3060 : acc f 3060 10 = 1898904919446757873)
    (c3070 : acc f 3070 10 = 2491593796323972754)
    (c3080 : acc f 3080 10 = 3293561195076792352)
    (c3090 : acc f 3090 10 = 4343142606409568295)
    (c3100 : acc f 3100 10 = 5687875352818374586)
    (c3110 : acc f 3110 10 = 6061083087872733745)
    (c3120 : acc f 3120 10 = 2816625663422734592)
    (c3130 : acc f 3130 10 = 2102254944111609541)
    (c3140 : acc f 3140 10 = 2000413343997753643)
    (c3150 : acc f 3150 10 = 1900489873442332834)
    (c3160 : acc f 3160 10 = 1801527097213573534)
    (c3170 : acc f 3170 10 = 1712642917771420492)
    (c3180 : acc f 3180 10 = 1624203767453176880)
    (c3190 : acc f 3190 10 = 1544973713123780115)
    (c3200 : acc f 3200 10 = 1350733824516785011)
    (c3210 : acc f 3210 10 = 1195903671827732921)
    (c3220 : acc f 3220 10 = 1042818586644176393)
    (c3230 : acc f 3230 10 = 576831500130647407)
    (c3240 : acc f 3240 10 = 120356651671943491)
    (c3250 : acc f 3250 10 = 81691562725986373)
    (c3260 : acc f 3260 10 = 57991095924656617)
    (c3270 : acc f 3270 10 = 6084032000154342)
    (c3280 : acc f 3280 70 = 0)
    (c3350 : acc f 3350 70 = 0) :
    acc f 2400 1020 = 54245652086981531955 := by
  have h := (combine (combine (combine (combine (combine c2400 (combine c2500 c2600)) (combine c2700 (combine c2800 c2810))) (combine (combine c2820 (combine c2830 c2840)) (combine (combine c2850 c2860) (combine c2870 c2880)))) (combine (combine (combine c2890 (combine c2900 c2910)) (combine (combine c2920 c2930) (combine c2940 c2950))) (combine (combine c2960 (combine c2970 c2980)) (combine (combine c2990 c3000) (combine c3010 c3020))))) (combine (combine (combine (combine c3030 (combine c3040 c3050)) (combine c3060 (combine c3070 c3080))) (combine (combine c3090 (combine c3100 c3110)) (combine (combine c3120 c3130) (combine c3140 c3150)))) (combine (combine (combine c3160 (combine c3170 c3180)) (combine (combine c3190 c3200) (combine c3210 c3220))) (combine (combine c3230 (combine c3240 c3250)) (combine (combine c3260 c3270) (combine c3280 c3350))))))
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c2400 : acc (row 7 3781749 1426217) 2400 100 = 0 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c2500 : acc (row 7 3781749 1426217) 2500 100 = 0 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c2600 : acc (row 7 3781749 1426217) 2600 100 = 0 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c2700 : acc (row 7 3781749 1426217) 2700 100 = 0 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c2800 : acc (row 7 3781749 1426217) 2800 10 = 0 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c2810 : acc (row 7 3781749 1426217) 2810 10 = 137436233003873 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c2820 : acc (row 7 3781749 1426217) 2820 10 = 4525574609499569 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c2830 : acc (row 7 3781749 1426217) 2830 10 = 16653119510939194 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c2840 : acc (row 7 3781749 1426217) 2840 10 = 34029895813919474 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c2850 : acc (row 7 3781749 1426217) 2850 10 = 54228004975142772 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c2860 : acc (row 7 3781749 1426217) 2860 10 = 75191962943312099 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c2870 : acc (row 7 3781749 1426217) 2870 10 = 95145898772686104 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c2880 : acc (row 7 3781749 1426217) 2880 10 = 112527301523123696 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c2890 : acc (row 7 3781749 1426217) 2890 10 = 125923295622470586 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c2900 : acc (row 7 3781749 1426217) 2900 10 = 133387248500991928 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c2910 : acc (row 7 3781749 1426217) 2910 10 = 133188607912940311 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c2920 : acc (row 7 3781749 1426217) 2920 10 = 125922175810343548 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c2930 : acc (row 7 3781749 1426217) 2930 10 = 117635366638386847 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c2940 : acc (row 7 3781749 1426217) 2940 10 = 121077369262582433 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c2950 : acc (row 7 3781749 1426217) 2950 10 = 155196041442799932 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c2960 : acc (row 7 3781749 1426217) 2960 10 = 339053993175109345 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c2970 : acc (row 7 3781749 1426217) 2970 10 = 535717337835526742 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c2980 : acc (row 7 3781749 1426217) 2980 10 = 708900630290310619 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c2990 : acc (row 7 3781749 1426217) 2990 10 = 852087291298152819 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c3000 : acc (row 7 3781749 1426217) 3000 10 = 957086362345133918 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c3010 : acc (row 7 3781749 1426217) 3010 10 = 1014595697745999572 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c3020 : acc (row 7 3781749 1426217) 3020 10 = 1028762016274479082 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c3030 : acc (row 7 3781749 1426217) 3030 10 = 1084544116559635463 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c3040 : acc (row 7 3781749 1426217) 3040 10 = 1227230564919308626 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c3050 : acc (row 7 3781749 1426217) 3050 10 = 1481201573039069612 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c3060 : acc (row 7 3781749 1426217) 3060 10 = 1898904919446757873 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c3070 : acc (row 7 3781749 1426217) 3070 10 = 2491593796323972754 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c3080 : acc (row 7 3781749 1426217) 3080 10 = 3293561195076792352 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c3090 : acc (row 7 3781749 1426217) 3090 10 = 4343142606409568295 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c3100 : acc (row 7 3781749 1426217) 3100 10 = 5687875352818374586 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c3110 : acc (row 7 3781749 1426217) 3110 10 = 6061083087872733745 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c3120 : acc (row 7 3781749 1426217) 3120 10 = 2816625663422734592 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c3130 : acc (row 7 3781749 1426217) 3130 10 = 2102254944111609541 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c3140 : acc (row 7 3781749 1426217) 3140 10 = 2000413343997753643 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c3150 : acc (row 7 3781749 1426217) 3150 10 = 1900489873442332834 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c3160 : acc (row 7 3781749 1426217) 3160 10 = 1801527097213573534 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c3170 : acc (row 7 3781749 1426217) 3170 10 = 1712642917771420492 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c3180 : acc (row 7 3781749 1426217) 3180 10 = 1624203767453176880 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c3190 : acc (row 7 3781749 1426217) 3190 10 = 1544973713123780115 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c3200 : acc (row 7 3781749 1426217) 3200 10 = 1350733824516785011 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c3210 : acc (row 7 3781749 1426217) 3210 10 = 1195903671827732921 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c3220 : acc (row 7 3781749 1426217) 3220 10 = 1042818586644176393 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c3230 : acc (row 7 3781749 1426217) 3230 10 = 576831500130647407 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c3240 : acc (row 7 3781749 1426217) 3240 10 = 120356651671943491 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c3250 : acc (row 7 3781749 1426217) 3250 10 = 81691562725986373 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c3260 : acc (row 7 3781749 1426217) 3260 10 = 57991095924656617 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c3270 : acc (row 7 3781749 1426217) 3270 10 = 6084032000154342 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c3280 : acc (row 7 3781749 1426217) 3280 70 = 0 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem c3350 : acc (row 7 3781749 1426217) 3350 70 = 0 := by decide +kernel


theorem computed : acc (row 7 3781749 1426217) 2400 1020 = 54245652086981531955 :=
  aggregate (row 7 3781749 1426217) c2400 c2500 c2600 c2700 c2800 c2810 c2820 c2830 c2840 c2850 c2860 c2870 c2880 c2890 c2900 c2910 c2920 c2930 c2940 c2950 c2960 c2970 c2980 c2990 c3000 c3010 c3020 c3030 c3040 c3050 c3060 c3070 c3080 c3090 c3100 c3110 c3120 c3130 c3140 c3150 c3160 c3170 c3180 c3190 c3200 c3210 c3220 c3230 c3240 c3250 c3260 c3270 c3280 c3350

end TwinCert63
open TwinCert63

theorem Conjectures.TwinPrimes.OddtwinSevenGridCertificate : (by
  classical
  exact
        let grid := ((Finset.Ico 2400 3420) ×ˢ (Finset.Ico 2400 3420)).filter (fun p : ℕ × ℕ => p.2 ≤ p.1)
    let c : ℝ := 3781749/10000000
    let k : ℝ := c^2-1426217/10000000
    let step := fun i : ℕ =>
      if 8*(i+1) ≥ 3*7200 then (0:ℝ) else
      let t : ℝ := (i + 1/2 : ℝ)/7200
      let top := min (min (4*t-1) ((3-2*t)/5)) (max ((9-14*t)/8) ((3-t)/6))
      let m := max (365/1000) ((top+t+(1-2*t)/7)/2)
      (⌊(10:ℝ)^7 * ((t-c)*(m-c)-k)/(m-1/3)⌋ : ℝ) / 10^7
    let keep := fun i j : ℕ =>
      i+7200 ≤ 4*(j+1) ∧ 5*i+2*j ≤ 3*7200 ∧ 7200+5*j ≤ 7*(i+1) ∧
      (14*j+8*i ≤ 9*7200 ∨ j+6*i ≤ 3*7200)
    let live := grid.filter (fun p => keep p.1 p.2)
    let rho := fun i d : ℕ =>
      let top : ℝ := 71/(125*(d:ℝ))
      if i+1 ≤ 2*d then 1/(i:ℝ)
      else max (1/(i:ℝ)) top
    let cost : ℝ := ∑ x ∈ live,
      let i := x.1
      let j := x.2
      let A := 7200-2*(j+1)
      let B := 7200-2*(i+1)
      let w := fun (u v : ℝ) => |(u-c)*(v-c) - step j*(v-1/3) - step i*(u-1/3) - k|
      let corners := ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2, w (((j:ℝ)+a)/7200) (((i:ℝ)+b)/7200)
      6*(71/125)*7200^2 * corners * rho i A * rho j B / ((A:ℝ)^2 * (if i=j then 2 else 1))
    cost ≤ (54245652086981531955 : ℝ) / 100000000000000000000000) := by
  classical
  intro _grid _c _k _step _keep _live _rho _cost
  have hg := grid_le 7 3781749 1426217 54245652086981531955 (step 7 3781749 1426217) (by decide)
    (fun i hi => stair_eq _ _ _ i (by decide) (by decide) (by decide)
      (Finset.mem_Ico.mp hi).1) computed
  unfold live band keep cell ink rho step height mid top prec at hg
  simp only [Nat.cast_ofNat,show (7-2:ℕ) = 5 from rfl] at hg
  exact hg
