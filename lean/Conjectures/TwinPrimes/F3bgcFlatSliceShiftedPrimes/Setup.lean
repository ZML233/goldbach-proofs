import Conjectures.TwinPrimes.F3bgcFlatSliceShiftedPrimes.Balance

/-
SPDX-License-Identifier: Apache-2.0
Simultaneous choices of the smoothing width, moment length, cube
and square cutoffs. Exact decomposition of the prime test.
-/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace SliceShift
open FlatThree

variable {n t w H r k a l D j t' : ℕ} {P F c d Z h : R}

structure Setup (n t w H r k a : ℕ) : Prop where
  scale : Scale n t w H
  rates : Rates n r k
  tiny : Small n a
  moment : ∀ m, 0 < m → m ≤ n → MomentOK m r k
  cut : 100*a ≤ k
  margin : 1000000*(r*k) ≤ w

theorem Setup.big (s : Setup n t w H r k a) : 10 ≤ a := s.tiny.big
theorem Setup.size (s : Setup n t w H r k a) : 100000*k ≤ size n := by
  have := s.rates.more
  have := size_low n
  omega

theorem Setup.slim (s : Setup n t w H r k a) : k ≤ r*k :=
  Nat.le_mul_of_pos_left _ s.rates.fixed.pos

theorem Setup.long (s : Setup n t w H r k a) (hl : l ≤ 10*a) : 3*l < n := by
  have := s.rates.more
  have := s.cut
  have := s.big
  omega

theorem Setup.single (s : Setup n t w H r k a) (hl : l ≤ 10*a) (hj : j ≤ k)
    (hd : D+w ≤ 2*(n/3)+2) (hi : j+j+D ≥ t') :
    Level (n-3*l) t' r k (2000*(r*k)) := by
  have hm : 0 < n-3*l := by have := s.long hl; omega
  have hu : n-3*l < r*r*(k+1) := (Nat.sub_le ..).trans_lt s.rates.high
  exact uniform_level s.rates.huge hu (s.rates.small.shrink hm (Nat.sub_le ..))
    (s.moment _ hm (Nat.sub_le ..)) (by
      have := s.cut; have := s.margin; have := s.slim; have := s.big; omega)

theorem choose_lengths (hH : 10000000 ≤ H) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ok n → ∃ t w r k a, Setup n t w H r k a := by
  let r := 10000000*H^12
  have hH' : 1 ≤ H := by omega
  have hp : 1 ≤ H^12 := one_le_pow₀ hH'
  have hHp : 10000000 ≤ H^12 :=
    hH.trans (Nat.le_self_pow (by decide) _)
  have hr : 10000000 ≤ r := by unfold r; omega
  have hr' : 1 ≤ r := by omega
  have hrr := Nat.mul_pos hr' hr'
  obtain ⟨K,hK⟩ := fixed_params r hr'
  obtain ⟨B,hB⟩ := uniform_params r (r*r) hrr
  obtain ⟨A,hA⟩ := uniform_params r ((r*r)*100) (by positivity)
  refine ⟨(K+B+100*A+1)*(r*r),fun n hn ho => ?_⟩
  let k := n/(r*r)
  let a := k/100
  let t := n/10000000
  let w := n/(H^12)
  have hk : K+B+100*A+1 ≤ k := (Nat.le_div_iff_mul_le hrr).mpr hn
  have hl : r*(r*k) ≤ n := (mul_assoc r r k).symm.le.trans (Nat.mul_div_le ..)
  have hu : n < r*r*(k+1) := Nat.lt_mul_div_succ n hrr
  have hnp := lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) hrr) hn
  obtain ⟨hs,hm⟩ := hK n k (by omega) hnp hu
  have hh : n < r*r*100*(a+1) := by
    rw [mul_assoc (r*r)]
    exact hu.trans_le (Nat.mul_le_mul_left _ (by unfold a; omega))
  have hsa := (hA n a (by unfold a; omega) hnp hh).1
  have hmul := Nat.le_mul_of_pos_left k hr'
  have h₁ : k ≤ t := (Nat.le_div_iff_mul_le (by decide : 0 < 10000000)).mpr
    (by have := (Nat.mul_le_mul_right (r*k) hr).trans hl; omega)
  have h₂ : 1000000*(r*k) ≤ w := by
    refine (Nat.le_div_iff_mul_le hp).mpr (le_trans ?_ hl)
    conv_rhs => lhs; unfold r
    rw [show 1000000*(r*k)*H^12 = 1000000*H^12*(r*k) by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have h₃ : 1 ≤ w := by omega
  have ht : 10000000*t ≤ n := Nat.mul_div_le ..
  have ht' : n < 10000000*(t+1) := Nat.lt_mul_div_succ _ (by decide)
  have hw : w*H^12 ≤ n := Nat.div_mul_le_self ..
  have hw' : n < H^12*(w+1) := Nat.lt_mul_div_succ _ hp
  have hst : Small n t := ⟨hs.small.big.trans h₁,hnp,hs.small.poly.trans (nPow h₁),
    fun p hp hd => (hs.small.div p hp hd).trans (nPow h₁)⟩
  refine ⟨t,w,r,k,a,⟨ho,hst,ht,ht',h₃,?_,hH',hw,?_⟩,
    ⟨hs,hm,by omega,hl,hu⟩,hsa,fun m hm hm' => (hB _ _ (by omega) hm (hm'.trans_lt hu)).2,
    Nat.mul_div_le ..,h₂⟩
  · have := (Nat.mul_le_mul_left w hHp).trans hw
    omega
  · have hx : w+1 ≤ 2*w := by omega
    exact hw'.le.trans ((Nat.mul_le_mul_left _ hx).trans (by exact le_of_eq (by ring)))

def slope (n w : ℕ) (j : ℕ) : ℝ :=
  (j:ℝ)-((n/3:ℕ):ℝ)+4*offset w - cutoff n w j

def lowerW (n w D : ℕ) := if n/3+w < n-D then slope n w (n-D) else 0
def upperW (n w D : ℕ) := if D+w < n/3 then slope n w D else 0

theorem slope_split (hw : 1 ≤ w) (_hD : D ≤ n) :
    slope n w (n-D) = lowerW n w D + upperW n w (n-D) := by
  unfold lowerW upperW
  split
  · rw [ite_eq_right (by omega),add_zero]
  split
  · rw [zero_add]
  rw [slope,cutoff_line hw (by omega) (by omega),sub_self,zero_add]

theorem slope_le (s : Setup n t w H r k a) (hj : j ≤ n) :
    |slope n w j| ≤ (3:ℝ)^(2*a) := by
  have h₁ := (localized s.scale).bounded j
  have h₂ := offset_bound s.scale.wp
  have h₃ : (w:ℝ) ≤ n := by exact_mod_cast (show w ≤ n by have := s.scale.wt; have := s.scale.low; omega)
  have h₄ : (j:ℝ) ≤ n := by exact_mod_cast hj
  have h₅ : ((n/3:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n 3
  have h₆ : (n:ℝ)+1 ≤ 3^a := by exact_mod_cast s.tiny.poly
  have h₇ : (7:ℝ) ≤ 3^a := by
    exact le_trans (by norm_num : (7:ℝ) ≤ 3^2) (rPow (by have := s.big; omega))
  have he : |slope n w j| ≤ 7*((n:ℝ)+1) := by
    rw [abs_le] at h₁
    rw [abs_le,slope]
    constructor <;> linarith
  rw [two_mul,pow_add]
  exact he.trans (mul_le_mul h₇ h₆ (by positivity) (by positivity))

def byDiv (P : R) (f : ℕ → ℝ) := ∑ d ∈ divs P, mu d*f d.natDegree

theorem divisor_flip (hp : P ∈ M n) (f : ℕ → ℝ) :
    (∑ d ∈ divs P, mu d*f (n-d.natDegree))*sfFlag P =
      mu P * byDiv P f := by
  obtain ⟨hm,hdeg⟩ := mMem.mp hp
  have hd (d : R) (hd : d ∈ divs P) :
      P/d ∈ divs P ∧ d*(P/d) = P ∧ d.natDegree+(P/d).natDegree = n ∧ P/(P/d) = d := by
    obtain ⟨h₁,h₂⟩ := (div_mem hm.ne_zero).mp hd
    obtain ⟨h₃,h₄,h₅⟩ := mon_div hm h₁ h₂
    exact ⟨(div_mem hm.ne_zero).mpr ⟨h₃,⟨d,h₄.symm.trans (mul_comm _ _)⟩⟩,h₄,h₅.trans hdeg,div_div hm h₁ h₂⟩
  rw [sum_mul,byDiv,mul_sum]
  refine sum_bij' (fun d _ => P/d) (fun d _ => P/d) (fun _ h => (hd _ h).1)
    (fun _ h => (hd _ h).1) (fun _ h => (hd _ h).2.2.2) (fun _ h => (hd _ h).2.2.2) ?_
  intro d hh
  obtain ⟨h₁,he,h₂,_⟩ := hd d hh
  have hs := split_sign ((div_mem hm.ne_zero).mp hh).1 ((div_mem hm.ne_zero).mp h₁).1
  rw [he] at hs
  rw [show n-d.natDegree = (P/d).natDegree by omega,mul_right_comm,hs]
  ring

theorem prime_test (hn : 0 < n) (hw : 1 ≤ w) (hp : P ∈ M n) :
    (if Irreducible P then (n:ℝ) else 0) =
    byDiv P (lowerW n w)*sfFlag P +
      mu P * byDiv P (upperW n w) + mu P * byDiv P (cutoff n w) := by
  obtain ⟨hm,hd⟩ := mMem.mp hp
  have h₀ : P ≠ 1 := fun he => by rw [he,natDegree_one] at hd; omega
  have hμ : ∑ d ∈ divs P, mu d = 0 := by rw [mu_divs hm,ite_eq_right h₀]
  let u : ℝ := ((n/3:ℕ):ℝ)-4*offset w
  rw [← test_prime hn hp,← divisor_flip hp (upperW n w),← divisor_flip hp (cutoff n w),
    ← add_mul,← add_mul,byDiv,← sum_add_distrib,← sum_add_distrib]
  congr 1
  conv_lhs => rw [← sub_zero (∑ d ∈ divs P, testWeight n d),
    ← zero_mul u,← hμ, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun d h => ?_
  have hh := (natDegree_le_of_dvd ((div_mem hm.ne_zero).mp h).2 hm.ne_zero).trans hd.le
  rw [testWeight,← mul_add (mu d),← slope_split hw hh,slope,Nat.cast_sub hh]
  unfold u
  ring

def divisorsAt (D : ℕ) (P : R) := ∑ d ∈ sfM D, if d ∣ P then mu d else 0

theorem byDiv_degrees (hp : P ∈ M n) (f : ℕ → ℝ) :
    byDiv P f = ∑ D ∈ range (n+1), f D * divisorsAt D P := by
  obtain ⟨hm,hd⟩ := mMem.mp hp
  have he : shortDivs P (n+1) = divs P :=
    filter_eq_self.mpr fun _ h => Nat.lt_succ_of_le
      ((natDegree_le_of_dvd ((div_mem hm.ne_zero).mp h).2 hm.ne_zero).trans hd.le)
  rw [byDiv,← he,by_degree hm]
  refine sum_congr rfl fun D _ => ?_
  rw [divisorsAt,sfM,sum_filter,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [(mMem.mp hd).2]
  by_cases h : Squarefree d
  · rw [ite_eq_left h]
    split <;> ring
  simp [mu_sf,h]

def localPiece (n l D : ℕ) (Z h c : R) (v : R → ℝ) :=
  ∑ F ∈ flat (n-3*l), mu F * (v (revertP Z h c F) * divisorsAt D (revertP Z h c F))

theorem local_expand (n l D : ℕ) (Z h c : R) (v : R → ℝ) :
    localPiece n l D Z h c v = ∑ d ∈ sfM D, mu d *
      ∑ F ∈ flat (n-3*l) with d ∣ revertP Z h c F, mu F * v (revertP Z h c F) := by
  unfold localPiece divisorsAt
  simp only [mul_sum,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => sum_congr rfl fun F _ => ?_
  split <;> ring

theorem upper_piece (s : Setup n t w H r k a) (ht : Twist n Z h)
    (hc : c ∈ M l) (hl : l ≤ 10*a) (hcop : IsCoprime c h) (D : ℕ) :
    |upperW n w D * localPiece n l D Z h c mu| ≤ (3:ℝ)^(size n-10*k) := by
  rw [upperW]
  split
  · rename_i hd
    have hb : Band n k r l D := s.rates.band (by have := s.cut; omega) (by have := s.margin; omega)
    have hh := double_sum ht hc hcop hb
    rw [abs_mul,local_expand]
    have hx : |localPiece n l D Z h c mu| ≤ (3:ℝ)^(size n-14*k) := by
      rw [local_expand]
      refine (abs_sum_le_sum_abs ..).trans (le_trans (sum_le_sum fun d _ => ?_) hh)
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (mu_le _)
    rw [← local_expand]
    refine (mul_le_mul (slope_le s (by omega)) hx (abs_nonneg _) (by positivity)).trans ?_
    rw [← pow_add]
    exact rPow (by have := s.cut; have := s.size; omega)
  rw [zero_mul,abs_zero]
  positivity

theorem Twist.rev_mem (ht : Twist n Z h) (hc : c ∈ M l) (hl : 3*l ≤ n)
    (hf : F ∈ flat (n-3*l)) : revertP Z h c F ∈ flat n :=
  ht.back_flat (peel_flat ht.okn hc hf hl)

theorem Twist.rev_inj (ht : Twist n Z h) (hc : c.Monic) :
    Function.Injective (revertP Z h c) :=
  fun _ _ he => mul_left_cancel₀ (pow_ne_zero _ hc.ne_zero)
    (sub_left_inj.mp (mul_left_cancel₀ ht.zn he))

def linePiece (n l : ℕ) (Z h c : R) (f : ℕ → ℝ) (v : R → ℝ) :=
  ∑ F ∈ flat (n-3*l), mu F * (v (revertP Z h c F) * byDiv (revertP Z h c F) f)

theorem line_expand (ht : Twist n Z h) (hc : c ∈ M l) (hl : 3*l ≤ n)
    (f : ℕ → ℝ) (v : R → ℝ) :
    linePiece n l Z h c f v =
      ∑ D ∈ range (n+1), f D * localPiece n l D Z h c v := by
  unfold linePiece localPiece
  simp only [mul_sum]
  rw [sum_comm (s := range (n+1))]
  refine sum_congr rfl fun F hF => ?_
  rw [byDiv_degrees (fMem.mp (ht.rev_mem hc hl hF)).1]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end SliceShift
