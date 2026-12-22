import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

namespace DGrid
open Finset

def m5 (k : ℕ) := max 52560 (min (23*(2*k+1)-57600) (57600+(2*k+1)))
def m7 (k : ℕ) := max 367920 (min (165*(2*k+1)-432000) (374400+11*(2*k+1)))
def gn (a b l t m : ℕ) :=
  (10000000*t*m + b*l*l + 10000000*l*(m-l/3) - a*l*(t+m))/(l*(m-l/3))
def G5 (k : ℕ) :=
  if k+1 < 2700 then gn 3768155 1416483 144000 (10*(2*k+1)) (m5 k) else 10000000
def G7 (k : ℕ) :=
  if k+1 < 2700 then gn 3781749 1426217 1008000 (70*(2*k+1)) (m7 k) else 10000000
def qg (n : ℕ) (c r : ℚ) (k : ℕ) :=
  let t : ℚ := ((k : ℚ) + 1/2)/7200
  let m := max (365/1000) ((min (4*t-1) ((3-2*t)/5) + t + (1-2*t)/n)/2)
  if k+1 < 2700 then (⌊10000000 * (t*m-c*(t+m)+r)/(m-1/3)⌋ : ℤ) / (10000000 : ℚ) else 0
def QB (i d : ℕ) :=
  if i+1 ≤ 2*d then 7200/(i : ℚ) else max (7200/(i : ℚ)) (71*7200/(125*(d : ℚ)))
def bn (i d : ℕ) := if i+1 ≤ 2*d ∨ 71*i ≤ 125*d then 7200 else 511200
def bd (i d : ℕ) := if i+1 ≤ 2*d ∨ 71*i ≤ 125*d then i else 125*d
def fn (a b g s t : ℕ) :=
  let p := 10000000*s*t + b*51840000 + 72000000000*(s-2400)
  let q := a*7200*(s+t) + g*7200*(s-2400)
  (p-q)+(q-p)
def qf (a b g : ℚ) (s t : ℕ) :=
  let u := (s:ℚ)/7200
  let v := (t:ℚ)/7200
  |u*v-a*(u+v)+b-g*(u-1/3)|
def W (a b g j i : ℕ) :=
  let d := 7200-2*(j+1)
  let e := 7200-2*(i+1)
  let v := fn a b g i j + fn a b g (i+1) j + fn a b g i (j+1) + fn a b g (i+1) (j+1)
  let p := 42600000000000000000000000 * bn i d * bn j e * v
  let q := 64800000000000000 * d * d * bd i d * bd j e
  (p+q-1)/q
def qw (a b g : ℚ) (j i : ℕ) :=
  let d := 7200 - 2*(j+1)
  let e := 7200 - 2*(i+1)
  let F := qf a b g
  ⌈(10:ℚ)^23 * 6*71 * QB i d * QB j e * (F i j + F (i+1) j + F i (j+1) + F (i+1) (j+1)) /
      (125 * (d:ℚ)^2)⌉₊
def lo (n j : ℕ) := max j ((7199+(n-2)*j)/n)
def hi (j : ℕ) := 1 + min 3419 (min (4*(j+1)-7200)
    (min ((21600-2*j)/5) (max ((64800-14*j)/8) ((21600-j)/6))))
def zone (n j i : ℕ) : Prop := i ≤ 4*(j+1)-7200 ∧ 5*i+2*j ≤ 21600 ∧
  n*(i+1) ≥ 7200+(n-2)*j ∧ (14*j+8*i ≤ 64800 ∨ j+6*i ≤ 21600)
instance (n j i : ℕ) : Decidable (zone n j i) := by unfold zone; infer_instance

def roll (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => roll f a k + f (a+k)
def row (n a b : ℕ) (G : ℕ → ℕ) (j : ℕ) : ℕ :=
  roll (W a b (G j) j) (lo n j) (hi j - lo n j)
def r5 := row 5 3768155 1416483 G5
def r7 := row 7 3781749 1426217 G7

end DGrid

namespace DGrid

theorem m5_eq (k : ℕ) (hk : 2400 ≤ k) (hu : k+1 < 2700) :
    let t : ℚ := ((k:ℚ)+1/2)/7200
    max (365/1000) ((min (4*t-1) ((3-2*t)/5) + t + (1-2*t)/5)/2) = (m5 k:ℚ)/144000 ∧
      25*m5 k ≥ 9*144000 ∧ 2*m5 k ≤ 144000 := by
  dsimp only [m5]
  refine ⟨?_, by omega⟩
  rw [Nat.cast_max, Nat.cast_min, Nat.cast_sub (show 57600 ≤ 23*(2*k+1) by omega),
    ← max_div_div_right (by norm_num : (0:ℚ) ≤ 144000),
    ← min_div_div_right (by norm_num : (0:ℚ) ≤ 144000),
    ← min_add_add_right, ← min_add_add_right, ← min_div_div_right (by norm_num : (0:ℚ) ≤ 2)]
  push_cast
  congr 1
  · ring
  · congr 1 <;> ring

theorem m7_eq (k : ℕ) (hk : 2400 ≤ k) (hu : k+1 < 2700) :
    let t : ℚ := ((k:ℚ)+1/2)/7200
    max (365/1000) ((min (4*t-1) ((3-2*t)/5) + t + (1-2*t)/7)/2) = (m7 k:ℚ)/1008000 ∧
      25*m7 k ≥ 9*1008000 ∧ 2*m7 k ≤ 1008000 := by
  dsimp only [m7]
  refine ⟨?_, by omega⟩
  rw [Nat.cast_max, Nat.cast_min, Nat.cast_sub (show 432000 ≤ 165*(2*k+1) by omega),
    ← max_div_div_right (by norm_num : (0:ℚ) ≤ 1008000),
    ← min_div_div_right (by norm_num : (0:ℚ) ≤ 1008000),
    ← min_add_add_right, ← min_add_add_right, ← min_div_div_right (by norm_num : (0:ℚ) ≤ 2)]
  push_cast
  congr 1
  · ring
  · congr 1 <;> ring

end DGrid

namespace DGrid

private theorem fn_sub (p q : ℕ) :
    |(p : ℚ) - q| = (((p-q)+(q-p) : ℕ) : ℚ) := by
  rcases le_total p q with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)),
      Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)),
      Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]

theorem fn_eq (a b g s t : ℕ) (hs : 2400 ≤ s) :
    qf ((a:ℚ)/10000000) ((b:ℚ)/10000000) (((g:ℚ)-10000000)/10000000) s t =
      (fn a b g s t : ℚ)/518400000000000 := by
  dsimp only [qf, fn]
  rw [← fn_sub, ← abs_of_pos (show (0:ℚ) < 518400000000000 by norm_num), ← abs_div]
  congr 1
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hs, Nat.cast_ofNat]
  ring

theorem B_eq (i d : ℕ) (hi : 0 < i) (hd : 0 < d) :
    QB i d = (bn i d : ℚ)/(bd i d : ℚ) ∧ 0 < bd i d := by
  by_cases h : i+1 ≤ 2*d
  · simp [QB, bn, bd, h, hi]
  by_cases h' : 71*i ≤ 125*d
  · have hc : 71*(i:ℚ) ≤ 125*(d:ℚ) := by exact_mod_cast h'
    have he : 71*7200/(125*(d:ℚ)) ≤ 7200/(i:ℚ) :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
    simp [QB, bn, bd, h, h', max_eq_left he, hi]
  · have hc : 125*(d:ℚ) < 71*(i:ℚ) := by exact_mod_cast lt_of_not_ge h'
    have he : 7200/(i:ℚ) ≤ 71*7200/(125*(d:ℚ)) :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
    norm_num [QB, bn, bd, h, h', hd]
    norm_num at he
    exact he

end DGrid

namespace DGrid
open Finset

private theorem grid_hi {j i : ℕ} (hj : j ∈ Ico 2400 3420) :
    i < hi j ↔ i < 3420 ∧ i ≤ 4*(j+1)-7200 ∧ 5*i+2*j ≤ 21600 ∧
        (14*j+8*i ≤ 64800 ∨ j+6*i ≤ 21600) := by
  rw [mem_Ico] at hj
  unfold hi
  rw [Nat.add_comm 1, Nat.lt_succ_iff]
  simp only [le_min_iff, le_max_iff]
  omega

theorem zone_mem {n j i : ℕ} (hn : n = 5 ∨ n = 7) (hj : j ∈ Ico 2400 3420) :
    i ∈ Ico (lo n j) (hi j) ↔ i ∈ Ico j 3420 ∧ zone n j i := by
  rw [mem_Ico, mem_Ico, grid_hi hj]
  unfold lo zone
  rw [max_le_iff]
  rcases hn with rfl | rfl <;> omega

theorem zone_good {n j i : ℕ} (hn : n = 5 ∨ n = 7) (hj : j ∈ Ico 2400 3420)
    (hi : i ∈ Ico j 3420) (hz : zone n j i) : j < i ∧ 2700 ≤ i+1 := by
  rw [mem_Ico] at hj hi
  have h := hz.2.2.1
  rcases hn with rfl | rfl <;> omega

theorem roll_eq (f : ℕ → ℕ) (a b : ℕ) : roll f a (b-a) = ∑ i ∈ Ico a b, f i := by
  have h (k : ℕ) : roll f a k = ∑ i ∈ Ico a (a+k), f i := by
    induction k with
    | zero => simp [roll]
    | succ k ih =>
      rw [roll, ih, ← Nat.add_assoc, sum_Ico_succ_top (Nat.le_add_right a k)]
  rcases le_total a b with hab | hba
  · rw [h, Nat.add_sub_of_le hab]
  · rw [Nat.sub_eq_zero_of_le hba, roll, Ico_eq_empty_of_le hba, sum_empty]

end DGrid

namespace DGrid

private theorem floorShift (x : ℚ) (p q k : ℕ) (he : x + k = (p:ℚ)/q) :
    ((⌊x⌋ : ℤ) : ℚ) = ((p/q : ℕ) : ℚ) - k := by
  have h := congrArg Int.floor he
  rw [Int.floor_add_natCast, Rat.floor_natCast_div_natCast, ← Int.natCast_ediv] at h
  rw [eq_sub_of_add_eq h, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]

private theorem numeratorBound {a b l t m : ℚ} (hl : 0 < l)
    (ht : 3*t ≥ l) (ht' : 2*t ≤ l) (hm : 25*m ≥ 9*l) (hm' : 2*m ≤ l)
    (ha : a ≤ 3800000) (hb : 1400000 ≤ b) :
    a*l*(t+m) ≤ 10000000*t*m + b*l*l + 10000000*l*(m-l/3) := by
  have hp := mul_nonneg (show 0 ≤ 3*t-l by linarith) (show 0 ≤ 3*m-l by linarith)
  have hx := mul_nonneg (show 0 ≤ l-(t+m) by linarith) hl.le
  have hy := mul_nonneg (show 0 ≤ 25*m-9*l by linarith) hl.le
  have hu := mul_nonneg (sub_nonneg.mpr ha) (mul_nonneg hl.le (show 0 ≤ t+m by linarith))
  have hv := mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg l)
  linarith only [hp, hx, hy, hu, hv, sq_nonneg l]

theorem g_eq (a b l t m : ℕ) (hl : 0 < l) (hd : 3 ∣ l) (ht : 3*t ≥ l)
    (ht' : 2*t ≤ l) (hm : 25*m ≥ 9*l) (hm' : 2*m ≤ l)
    (ha : a ≤ 3800000) (hb : 1400000 ≤ b) :
    let x := (t:ℚ)/l
    let y := (m:ℚ)/l
    (⌊10000000 * (x*y-((a:ℚ)/10000000)*(x+y)+(b:ℚ)/10000000)/(y-1/3)⌋ : ℤ) /
      (10000000 : ℚ) = ((gn a b l t m:ℚ)-10000000)/10000000 := by
  intro x y
  have he : 3 * (l/3) = l := Nat.mul_div_cancel' hd
  have hml : l/3 < m := by omega
  have hc : ((m-l/3 : ℕ) : ℚ) = (m:ℚ) - l/3 := by
    rw [Nat.cast_sub hml.le]
    have he' : 3 * ((l/3 : ℕ) : ℚ) = l := by exact_mod_cast he
    linarith
  have hl' : 0 < (l:ℚ) := by exact_mod_cast hl
  have hn : a*l*(t+m) ≤ 10000000*t*m + b*l*l + 10000000*l*(m-l/3) := by
    have hq := numeratorBound (a := a) (b := b) (t := t) (m := m) hl'
      (by exact_mod_cast ht) (by exact_mod_cast ht') (by exact_mod_cast hm)
      (by exact_mod_cast hm') (by exact_mod_cast ha) (by exact_mod_cast hb)
    rw [← hc] at hq
    exact_mod_cast hq
  let p := 10000000*t*m + b*l*l + 10000000*l*(m-l/3) - a*l*(t+m)
  let q := l*(m-l/3)
  let v := 10000000 * (x*y-((a:ℚ)/10000000)*(x+y)+(b:ℚ)/10000000)/(y-1/3)
  have hv : v + ((10000000 : ℕ) : ℚ) = (p:ℚ)/q := by
    have hmp : 0 < (m:ℚ)-l/3 := by
      rw [← hc]
      exact_mod_cast Nat.sub_pos_of_lt hml
    have hyp : 0 < (m:ℚ)/l-1/3 := sub_pos.mpr ((lt_div_iff₀ hl').mpr (by linarith only [hmp]))
    have hm3 : (m:ℚ)*3-l ≠ 0 := by linarith only [hmp]
    dsimp only [v, x, y, p, q]
    rw [Nat.cast_sub hn]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hc]
    field_simp [hm3]
    ring
  have hv' := floorShift v p q 10000000 hv
  rw [Nat.cast_ofNat] at hv'
  exact congrArg (fun r : ℚ => r / 10000000) hv'

end DGrid

namespace DGrid
open Finset
theorem G7_eq (k : ℕ) (hk : k ∈ Ico 2400 3420) :
    qg 7 ((3781749:ℚ)/10000000) ((1426217:ℚ)/10000000) k =
      ((G7 k:ℚ)-10000000)/10000000 := by
  rw [mem_Ico] at hk
  by_cases h : k+1 < 2700
  · obtain ⟨hm,hm1,hm2⟩ := m7_eq k hk.1 h
    have ha : (((70*(2*k+1):ℕ):ℚ)/1008000) = ((k:ℚ)+1/2)/7200 := by
      push_cast
      ring
    have ht := g_eq 3781749 1426217 1008000 (70*(2*k+1)) (m7 k) (by decide) (by decide) (by omega)
      (by omega) hm1 hm2 (by decide) (by decide)
    dsimp only at ht
    simp only [qg,G7,ite_eq_left h,Nat.cast_ofNat, hm]
    rw [Nat.cast_ofNat,ha] at ht
    exact ht
  · simp only [qg,G7,ite_eq_right h,Nat.cast_ofNat,sub_self,zero_div]

end DGrid

namespace DGrid
open Finset

private theorem ceil_ratio (p : ℕ) {q : ℕ} (hq : 0 < q) :
    ⌈(p : ℚ) / q⌉₊ = (p+q-1) / q := by
  refine eq_of_forall_ge_iff fun n => ?_
  rw [Nat.ceil_le, div_le_iff₀ (by exact_mod_cast hq : 0 < (q : ℚ))]
  norm_cast
  conv_rhs => rw [Nat.le_iff_lt_add_one, Nat.div_lt_iff_lt_mul hq]
  simp only [Nat.add_mul, Nat.one_mul]
  omega

private theorem ceil_weight (d c C b B v w x y : ℕ) (hd : 0 < d) (hb : 0 < b) (hB : 0 < B) :
    ⌈(10:ℚ)^23 * 6*71 * ((c : ℚ)/b) * ((C : ℚ)/B) *
      ((v : ℚ)/518400000000000 + (w : ℚ)/518400000000000 +
       (x : ℚ)/518400000000000 + (y : ℚ)/518400000000000) /
      (125 * (d : ℚ)^2)⌉₊ =
    (42600000000000000000000000 * c * C * (v+w+x+y) +
      64800000000000000 * d * d * b * B - 1) / (64800000000000000 * d * d * b * B) := by
  have hq : 0 < 64800000000000000 * d * d * b * B := by positivity
  rw [← ceil_ratio _ hq]
  congr 1
  push_cast
  field_simp
  ring

theorem W_eq
    (hf : ∀ a b g s t : ℕ, 2400 ≤ s →
      qf ((a:ℚ)/10000000) ((b:ℚ)/10000000) (((g:ℚ)-10000000)/10000000) s t =
      (fn a b g s t : ℚ)/518400000000000)
    (hB : ∀ i d : ℕ, 0 < i → 0 < d →
      QB i d = (bn i d:ℚ)/(bd i d:ℚ) ∧ 0 < bd i d)
    (a b g j i : ℕ) (hj : j ∈ Finset.Ico 2400 3420) (hi : i ∈ Finset.Ico j 3420) :
    qw ((a:ℚ)/10000000) ((b:ℚ)/10000000) (((g:ℚ)-10000000)/10000000) j i =
      W a b g j i := by
  obtain ⟨hj0,hj1⟩ := mem_Ico.mp hj
  obtain ⟨hi0,hi1⟩ := mem_Ico.mp hi
  have hd : 0 < 7200-2*(j+1) := by omega
  have he : 0 < 7200-2*(i+1) := by omega
  obtain ⟨hbi,hdi⟩ := hB i _ (by omega) hd
  obtain ⟨hbj,hdj⟩ := hB j _ (by omega) he
  have h0 : 2400 ≤ i := hj0.trans hi0
  have h1 : 2400 ≤ i+1 := by omega
  unfold qw W
  dsimp only
  rw [hbi, hbj, hf a b g i j h0, hf a b g (i+1) j h1,
    hf a b g i (j+1) h0, hf a b g (i+1) (j+1) h1]
  exact ceil_weight _ _ _ _ _ _ _ _ _ hd hdi hdj

end DGrid

namespace DGrid
open Finset

def whole (n a b : ℕ) : ℕ :=
    let c : ℚ := (a:ℚ)/10000000
    let r : ℚ := (b:ℚ)/10000000
    let g := qg n c r
    let B := QB
    let W := fun (j i : ℕ) =>
      let d := 7200 - 2*(j+1)
      let b := 7200 - 2*(i+1)
      let F := fun (s t : ℕ) =>
        let u := (s : ℚ)/7200
        let v := (t : ℚ)/7200
        |u*v-c*(u+v)+r-g i*(v-1/3)-g j*(u-1/3)|
      ⌈(10:ℚ)^23 * 6*71 * B i d * B j b * (F i j + F (i+1) j + F i (j+1) + F (i+1) (j+1)) /
        (125 * (d:ℚ)^2 * (if i=j then 2 else 1))⌉₊
    ∑ j ∈ Ico 2400 3420, ∑ i ∈ Ico j 3420, if zone n j i then W j i else 0

theorem row_eq (n a b : ℕ) (G : ℕ → ℕ) (hn : n=5 ∨ n=7)
    (hg : ∀ j ∈ Ico 2400 3420, qg n ((a:ℚ)/10000000) ((b:ℚ)/10000000) j =
      ((G j:ℚ)-10000000)/10000000)
    (hw : ∀ g j i : ℕ, j ∈ Ico 2400 3420 → i ∈ Ico j 3420 →
      qw ((a:ℚ)/10000000) ((b:ℚ)/10000000) (((g:ℚ)-10000000)/10000000) j i =
        W a b g j i) : whole n a b = roll (row n a b G) 2400 1020 := by
  refine Eq.trans ?_ (roll_eq (row n a b G) 2400 3420).symm
  dsimp only [whole]
  refine sum_congr rfl fun j hj => ?_
  have hs : (Ico j 3420).filter (zone n j) = Ico (lo n j) (hi j) := by
    ext i
    exact mem_filter.trans (zone_mem hn hj).symm
  rw [← sum_filter, hs, row, roll_eq]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨him, hz⟩ := (zone_mem hn hj).mp hi
  obtain ⟨hlt, hcut⟩ := zone_good hn hj him hz
  have hzq : qg n ((a:ℚ)/10000000) ((b:ℚ)/10000000) i = 0 := by
    simp only [qg, ite_eq_right (not_lt.mpr hcut)]
  rw [← hw (G j) j i hj him]
  simp only [hzq, zero_mul, sub_zero, hg j hj, ite_eq_right hlt.ne', mul_one, qw, qf]

end DGrid

namespace DGrid
private theorem chain {f : ℕ → ℕ} {a n m x y : ℕ}
    (p : roll f a n = x) (q : roll f (a+n) m = y) : roll f a (n+m) = x+y := by
  rw [← p,← q]
  clear p q
  induction m with
  | zero => simp [roll]
  | succ k ih => rw [Nat.add_succ, roll, ih, roll, Nat.add_assoc a, Nat.add_assoc]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2400 : roll r7 2400 103 = 0 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2503 : roll r7 2503 12 = 6665969955546896 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2515 : roll r7 2515 12 = 42120745818343304 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2527 : roll r7 2527 12 = 100181916259650905 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2539 : roll r7 2539 12 = 175686105807247304 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2551 : roll r7 2551 12 = 264371458871595004 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2563 : roll r7 2563 12 = 350357076974993520 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2575 : roll r7 2575 12 = 431020633234084984 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2587 : roll r7 2587 12 = 498940247467179410 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2599 : roll r7 2599 12 = 545248908014950522 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2611 : roll r7 2611 12 = 540251887700548517 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2623 : roll r7 2623 12 = 388786233429155889 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2635 : roll r7 2635 12 = 226648431533591374 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2647 : roll r7 2647 12 = 89999715097546292 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2659 : roll r7 2659 12 = 78541801260599603 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2671 : roll r7 2671 12 = 181561564165669965 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2683 : roll r7 2683 12 = 283414093458313624 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2695 : roll r7 2695 12 = 5150851390500450223 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2707 : roll r7 2707 12 = 6405709946011844311 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2719 : roll r7 2719 12 = 5063459791332982079 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2731 : roll r7 2731 12 = 3761355458514499549 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2743 : roll r7 2743 12 = 2508958397959228157 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2755 : roll r7 2755 12 = 1313439354598889993 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2767 : roll r7 2767 12 = 639529044442867621 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2779 : roll r7 2779 12 = 998116683061224422 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2791 : roll r7 2791 12 = 1878405101743877506 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2803 : roll r7 2803 12 = 2529204318947511777 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2815 : roll r7 2815 12 = 2805045138067200389 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2827 : roll r7 2827 12 = 2783440399010379103 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2839 : roll r7 2839 12 = 2552935370990104244 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2851 : roll r7 2851 12 = 2670854333914583047 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2863 : roll r7 2863 12 = 2670220065805264206 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2875 : roll r7 2875 12 = 2480767024125752812 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2887 : roll r7 2887 12 = 2064410966626608073 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2899 : roll r7 2899 12 = 1377045992633825882 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2911 : roll r7 2911 9 = 388106519645421448 := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem block2920 : roll r7 2920 500 = 0 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem cert7 : roll r7 2400 1020 = 54245652086981531955 :=
  (chain (chain (chain (chain (chain (chain block2400 block2503) (chain block2515 block2527)) (chain (chain block2539 block2551) (chain block2563 block2575))) (chain (chain (chain block2587 block2599) (chain block2611 block2623)) (chain (chain block2635 block2647) (chain block2659 block2671)))) (chain (chain (chain (chain block2683 block2695) (chain block2707 block2719)) (chain (chain block2731 block2743) (chain block2755 block2767))) (chain (chain (chain block2779 block2791) (chain block2803 block2815)) (chain (chain block2827 block2839) (chain block2851 block2863))))) (chain (chain (chain block2875 block2887) (chain block2899 block2911)) block2920))

end DGrid

/- In the stratified square estimate for the DSW seven-step problem, this is the
   contribution of the prescribed wedge. zone_mem and zone_good remove
   all zero cells and the diagonal. m7_eq, g_eq, fn_eq, B_eq and W_eq
   transport floor, absolute value, maximum and ceiling exactly.
   row_eq reindexes without loss. Kernel-checked sums give the final bound. -/
open DGrid
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
theorem Conjectures.Goldbach.DswStepCellSumSeven : (by
  classical
  exact
    let c : ℚ := 3781749/10000000
    let r : ℚ := 1426217/10000000
    let g := fun k : ℕ =>
      let t : ℚ := ((k : ℚ) + 1/2)/7200
      let m := max (365/1000) ((min (4*t-1) ((3-2*t)/5) + t + (1-2*t)/7)/2)
      if k+1 < 2700 then (⌊10000000 * (t*m-c*(t+m)+r)/(m-1/3)⌋ : ℤ) / (10000000 : ℚ) else 0
    let B := fun (i d : ℕ) =>
      if i+1 ≤ 2*d then 7200/(i : ℚ) else max (7200/(i : ℚ)) (71*7200/(125*(d : ℚ)))
    let W := fun (j i : ℕ) =>
      let d := 7200 - 2*(j+1)
      let b := 7200 - 2*(i+1)
      let F := fun (s t : ℕ) =>
        let u := (s : ℚ)/7200
        let v := (t : ℚ)/7200
        |u*v-c*(u+v)+r-g i*(v-1/3)-g j*(u-1/3)|
      ⌈(10:ℚ)^23 * 6*71 * B i d * B j b * (F i j + F (i+1) j + F i (j+1) + F (i+1) (j+1)) /
        (125 * (d:ℚ)^2 * (if i=j then 2 else 1))⌉₊
    (∑ j ∈ Finset.Ico 2400 3420, ∑ i ∈ Finset.Ico j 3420,
      if i ≤ 4*(j+1)-7200 ∧ 5*i+2*j ≤ 21600 ∧ 7*(i+1) ≥ 7200 + 5*j ∧ (14*j+8*i ≤ 64800 ∨ j+6*i ≤ 21600)
      then W j i else 0) ≤ 542457 * 10^14) := by
  change whole 7 3781749 1426217 ≤ 542457*10^14
  have h := row_eq 7 3781749 1426217 G7 (by norm_num) G7_eq (W_eq fn_eq B_eq 3781749 1426217)
  exact h.trans_le ((show roll r7 2400 1020 = 54245652086981531955 from cert7).trans_le (by decide))
