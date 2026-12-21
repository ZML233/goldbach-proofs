import Mathlib

import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.TriangleLogSaving.By17

/- The progression estimate supplies uniformity in the small divisors.
   For prime pairs use the second moment established in TriangleLogSaving.By17. -/

namespace LargeDiv
noncomputable section
open Finset Filter ArithmeticFunction
open Gap17 (P n gaps C)
open scoped Classical Topology

/- Split log into small prime powers, large primes, the diagonal prime,
and the tail of the proper prime powers. The small part can be treated
in progressions because the cube root lies below the square root. -/
def y (X : ℕ) := Nat.nthRoot 3 X
def J (X : ℕ) := Ioc X (2*X)
def L (X : ℕ) := Real.log X
def u (d : ℕ) : ℝ := if d.Prime then 0 else Λ d
def v (d : ℕ) : ℝ := if d.Prime then L d else 0
def R (X : ℕ) := (Icc 2 X).filter fun r => Nat.Prime r ∧ X < r^3
def D (S : Finset ℕ) (f : ℕ → ℝ) (m : ℕ) := ∑ d ∈ S, if d ∣ m then f d else 0
def small (X : ℕ) := D (Ioc 0 (y X)) (fun d => Λ d)
def large (X : ℕ) := D (R X) L
def tail (X : ℕ) := D (Ioc (y X) (2*X)) u
def strip (X H : ℕ) (w : ℕ → ℝ) :=
  ∑ h ∈ Ioc 0 H, ∑ q ∈ P X, if X+h < q then w (q-h) else 0
def full (X H : ℕ) (w : ℕ → ℝ) :=
  ∑ h ∈ Ioc 0 H, ∑ q ∈ P X, w (q-h)
def Δ (X H : ℕ) (w : ℕ → ℝ) := strip X H w/n X - (H:ℝ)*((∑ m ∈ J X, w m)/X)

lemma yiff {d X : ℕ} : d ≤ y X ↔ d^3 ≤ X := Nat.le_nthRoot_iff (by decide)
lemma yle (X : ℕ) : y X ≤ X :=
  (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (yiff.mp le_rfl)
lemma ypos {X : ℕ} (hx : 0 < X) : 0 < y X := yiff.mpr (by simp; omega)
lemma un (d : ℕ) : 0 ≤ u d := by unfold u; split <;> simp [vonMangoldt_nonneg]
lemma uv (d : ℕ) : u d + v d = Λ d := by
  by_cases h : d.Prime
  · simp [u,v,h,vonMangoldt_apply_prime h,L]
  · simp [u,v,h]
lemma jc (X : ℕ) : (J X).card = X := by simp [J,Nat.card_Ioc]; omega
lemma wp {q X : ℕ} (h : q ∈ P X) : X < q ∧ q ≤ 2*X ∧ q.Prime := by
  simpa only [P,mem_filter,mem_Ioc,and_assoc] using h

lemma d_sum (X d : ℕ) (a : ℝ) :
    (∑ m ∈ J X, if d ∣ m then a else 0) =
    (((2*X/d:ℕ):ℝ)-((X/d:ℕ):ℝ))*a := by
  have h (b : ℕ) : (∑ m ∈ Ioc 0 b, if d ∣ m then a else 0) = ((b/d:ℕ):ℝ)*a := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div]
  have t := sum_Ioc_consecutive (fun m => if d ∣ m then a else 0) (Nat.zero_le X)
    (by omega : X ≤ 2*X)
  rw [h,h] at t
  unfold J
  linarith

lemma d_all {m b : ℕ} (hm : 0 < m) (hb : m ≤ b) :
    D (Ioc 0 b) (fun d => Λ d) m = L m := by
  unfold D L
  rw [← sum_filter,← vonMangoldt_sum]
  congr 1
  ext d
  simp only [mem_filter,mem_Ioc,Nat.mem_divisors]
  exact ⟨fun h => ⟨h.2,hm.ne'⟩,fun h =>
    ⟨⟨Nat.pos_of_dvd_of_pos h.1 hm,(Nat.le_of_dvd hm h.1).trans hb⟩,h.1⟩⟩

lemma small_range {m : ℕ} (hm : 0 < m) (X : ℕ) :
    0 ≤ small X m ∧ small X m ≤ L m := by
  have hp (i : ℕ) : 0 ≤ if i ∣ m then Λ i else 0 := by
    split <;> simp [vonMangoldt_nonneg]
  unfold small D
  refine ⟨sum_nonneg (fun i _ => hp i), ?_⟩
  rw [← d_all hm (le_max_right (y X) m)]
  exact sum_le_sum_of_subset_of_nonneg
    (Ioc_subset_Ioc_right (le_max_left _ _)) (fun i _ _ => hp i)

set_option maxHeartbeats 1200000 in
lemma abel {b a : ℕ} {D : ℝ} (hD : 0 ≤ D) (f w : ℕ → ℝ)
    (hf : ∀ s, a ≤ s → s ≤ b → |∑ j ∈ Ioc a s, f j| ≤ D)
    (hw : ∀ j ∈ Ioc a b, 0 ≤ w j ∧ w j ≤ 1)
    (hd : ∀ j, a < j → j < b → w (j+1) ≤ w j) :
    |∑ j ∈ Ioc a b, f j * w j| ≤ D := by
  by_cases hab : a < b
  · have aux (k : ℕ) (ha : a < k) (hk : k ≤ b) :
        |(∑ j ∈ Ioc a k, f j*w j) - (∑ j ∈ Ioc a k, f j)*w k| ≤ D*(1-w k) := by
      induction k, ha using Nat.le_induction with
      | base =>
        rw [sum_Ioc_succ_top le_rfl,sum_Ioc_succ_top le_rfl]
        simp only [Ioc_self,sum_empty,zero_add,sub_self,abs_zero]
        exact mul_nonneg hD (sub_nonneg.mpr (hw _ (mem_Ioc.mpr ⟨by omega,hk⟩)).2)
      | succ k h ih =>
        specialize ih (by omega)
        rw [sum_Ioc_succ_top (by omega),sum_Ioc_succ_top (by omega)]
        rw [show (∑ j ∈ Ioc a k, f j*w j) + f (k+1)*w (k+1) -
                ((∑ j ∈ Ioc a k, f j)+f (k+1))*w (k+1) =
            ((∑ j ∈ Ioc a k, f j*w j) - (∑ j ∈ Ioc a k, f j)*w k) +
             (∑ j ∈ Ioc a k, f j)*(w k-w (k+1)) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hd k h hk))]
        exact (add_le_add ih (mul_le_mul_of_nonneg_right (hf k (by omega) (by omega))
          (sub_nonneg.mpr (hd k h hk)))).trans_eq (by ring)
    let z := (∑ j ∈ Ioc a b, f j) * w b
    have hz : |z| ≤ D*w b := by
      have h := (hw _ (mem_Ioc.mpr ⟨hab,le_rfl⟩)).1
      unfold z
      rw [abs_mul,abs_of_nonneg h]
      exact mul_le_mul_of_nonneg_right (hf b hab.le le_rfl) h
    simpa [z] using ((abs_add_le ((∑ j ∈ Ioc a b, f j*w j)-z) z).trans
      ((add_le_add (aux b hab le_rfl) hz).trans_eq (by ring : D*(1-w b)+D*w b = D)))
  · simp [Ioc_eq_empty_of_le (not_lt.mp hab),hD]

lemma d_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℝ) (m : ℕ) :
    D (Ioc a c) f m = D (Ioc a b) f m + D (Ioc b c) f m :=
  (sum_Ioc_consecutive _ hab hbc).symm

set_option maxHeartbeats 1200000 in
lemma parts {X m : ℕ} (hm : m ∈ J X) :
    L m = small X m + tail X m + (large X m + v m) := by
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hm
  have h3 : m ≠ 0 := by omega
  have h4 : D (Ioc X (2*X)) v m = v m := by
    have h (d : ℕ) (hd : d ∈ Ioc X (2*X)) : d ∣ m ↔ d = m :=
      ⟨fun e => (Nat.eq_of_dvd_of_lt_two_mul h3 e
        (by have := (mem_Ioc.mp hd).1; omega)).symm,by rintro rfl; exact dvd_refl _⟩
    unfold D
    exact (sum_congr rfl (fun i hi =>
      if_congr (h i hi) rfl rfl)).trans ((sum_ite_eq' _ m v).trans (ite_eq_left hm))
  have h5 : D (Ioc (y X) X) v m = large X m := by
    have he : (Ioc (y X) X).filter Nat.Prime = R X := by
      ext p
      simp only [mem_filter,mem_Ioc,R,mem_Icc,← not_le,yiff]
      constructor
      · exact fun h => ⟨⟨h.2.two_le,h.1.2⟩,h.2,h.1.1⟩
      · exact fun h => ⟨⟨h.2.2,h.1.2⟩,h.2.1⟩
    unfold large D
    rw [← he,sum_filter]
    apply sum_congr rfl
    intro i _
    unfold v
    split_ifs <;> rfl
  have h6 : D (Ioc (y X) (2*X)) (fun d => Λ d) m =
      tail X m + D (Ioc (y X) (2*X)) v m := by
    unfold tail D
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split
    · exact (uv i).symm
    · simp
  rw [← d_all (by omega : 0 < m) h2,d_split (Nat.zero_le (y X)) ((yle X).trans (by omega)),
    h6,d_split (yle X) (by omega) v,h4,h5]
  unfold small
  ring

set_option maxHeartbeats 1200000 in
lemma lin {X H : ℕ} {a b c : ℕ → ℝ} (e : ∀ m ∈ J X, a m = b m + c m) :
    Δ X H a = Δ X H b + Δ X H c := by
  have he : strip X H a = strip X H b + strip X H c := by
    unfold strip
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro h _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro q hq
    split
    · exact e _ (mem_Ioc.mpr (by have := wp hq; omega))
    · simp
  have hf : ∑ m ∈ J X, a m = (∑ m ∈ J X, b m) + ∑ m ∈ J X, c m :=
    (sum_congr rfl e).trans sum_add_distrib
  unfold Δ
  rw [he,hf]
  ring

lemma Delta_parts (X H : ℕ) :
    Δ X H L = Δ X H (small X) + Δ X H (tail X) + (Δ X H (large X) + Δ X H v) := by
  rw [lin (b := fun m => small X m + tail X m)
    (c := fun m => large X m + v m) (fun _ h => parts h),
    lin (b := small X) (c := tail X) (fun _ _ => rfl),
    lin (b := large X) (c := v) (fun _ _ => rfl)]

lemma D_le {X : ℕ} {S : Finset ℕ} (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ m ∈ J X, D S f m) ≤ 2*(X:ℝ)*∑ d ∈ S, f d/d := by
  unfold D
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro d _
  rw [d_sum]
  have hh : ((2*X/d:ℕ):ℝ) ≤ (2*(X:ℝ))/d := by
    simpa using (Nat.cast_div_le (α := ℝ) (m := 2*X) (n := d))
  exact (mul_le_mul_of_nonneg_right
    ((sub_le_self _ (Nat.cast_nonneg _)).trans hh) (hf d)).trans_eq (by ring)

lemma tailpos (X m : ℕ) : 0 ≤ tail X m := by
  unfold tail D
  apply sum_nonneg
  intro i _
  split
  · exact un _
  · exact le_rfl

set_option maxHeartbeats 1200000 in
lemma prime_strip {X H : ℕ} (hx : 0 < X) :
    |strip X H v - (C X H:ℝ)*L X| ≤ (C X H:ℝ) := by
  have he : strip X H v = ∑ q ∈ P X, ∑ h ∈ (gaps X H q).filter
      (fun h => Nat.Prime (q-h)), L (q-h) := by
    unfold strip
    rw [sum_comm]
    apply sum_congr rfl
    intro q _
    have e : Icc 1 H = Ioc 0 H := by ext; simp; omega
    simp only [gaps,sum_filter,e,v]
  rw [he,C,Nat.cast_sum,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun q hq => ?_))
  let S := (gaps X H q).filter (fun h => Nat.Prime (q-h))
  have hs : (S.card:ℝ) * L X = ∑ _ ∈ S, L X := by simp
  change |(∑ h ∈ S, L (q-h)) - S.card*L X| ≤ S.card
  rw [hs,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (1:ℝ))
    (fun h hh => ?_)).trans_eq (by simp))
  have e := (mem_filter.mp (mem_filter.mp hh).1).2
  have u := wp hq
  have e1 : (X:ℝ) ≤ ((q-h:ℕ):ℝ) := by exact_mod_cast (show X ≤ q-h by omega)
  have e2 : ((q-h:ℕ):ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast (show q-h ≤ 2*X by omega)
  unfold L
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by positivity) e1))]
  have e3 := Real.log_le_log ((by positivity : 0 < (X:ℝ)).trans_le e1) e2
  rw [Real.log_mul (by norm_num) (by positivity)] at e3
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

def Proper (A : ℝ) := 0 < A ∧ ∀ b : ℕ, ∑ d ∈ Ioc 0 b, u d ≤ A * Real.sqrt b

lemma proper_ex : ∃ A, Proper A := by
  obtain ⟨C,h⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨|C|+1,by positivity,fun b => ?_⟩
  have e := h b
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,sum_filter] at e
  simp only [u,ite_not] at e ⊢
  exact e.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (by positivity))

set_option maxHeartbeats 1200000 in
lemma tail_bound {A : ℝ} (ha : Proper A) (b : ℕ) {a : ℕ} (hp : 0 < a) :
    ∑ d ∈ Ioc a b, u d/d ≤ 4*A/Real.sqrt a := by
  have hA := ha.1
  have aux (k : ℕ) (m : ℕ) (hm : 0 < m) (hb : b ≤ 4^k*m) :
      ∑ d ∈ Ioc m b, u d/d ≤ 4*A/Real.sqrt m := by
    induction k generalizing m with
    | zero =>
      simp only [pow_zero,one_mul] at hb
      rw [Ioc_eq_empty_of_le hb,sum_empty]
      positivity
    | succ k ih =>
      have he : ∑ d ∈ Ioc m (4*m), u d/d ≤ 2*A/Real.sqrt m := by
        calc
          _ ≤ ∑ d ∈ Ioc m (4*m), u d/m := sum_le_sum (fun d hd =>
              div_le_div_of_nonneg_left (un d) (by positivity)
                (by exact_mod_cast (mem_Ioc.mp hd).1.le))
          _ ≤ A*Real.sqrt (4*m:ℕ)/m := by
            rw [← sum_div]
            exact div_le_div_of_nonneg_right
              ((sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (Nat.zero_le _))
                (fun i _ _ => un i)).trans (ha.2 _)) (by positivity)
          _ = _ := by
            have hs := Real.sq_sqrt (by positivity : 0 ≤ (m:ℝ))
            push_cast
            rw [Real.sqrt_mul (by norm_num),show Real.sqrt 4 = 2 by norm_num]
            field_simp
            nlinarith
      have hu : ∑ d ∈ Ioc (4*m) b, u d/d ≤ 2*A/Real.sqrt m := by
        have hl := ih (4*m) (by omega) (by rwa [pow_succ,mul_assoc] at hb)
        push_cast at hl
        rw [Real.sqrt_mul (by norm_num),show Real.sqrt 4 = 2 by norm_num] at hl
        exact hl.trans_eq (by ring)
      rcases le_total b (4*m) with hb'|hb'
      · exact ((sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right hb')
          (fun d _ _ => div_nonneg (un d) (by positivity))).trans he).trans
          (div_le_div_of_nonneg_right (by linarith) (by positivity))
      · rw [← sum_Ioc_consecutive _ (by omega : m ≤ 4*m) hb']
        exact (add_le_add he hu).trans_eq (by ring)
  exact aux b a hp (Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left (by decide : 2 ≤ 4) _).trans
    (Nat.le_mul_of_pos_right _ hp)))

set_option maxHeartbeats 1200000 in
lemma log_div_sum {b : ℕ} (hb : 0 < b) :
    (∑ d ∈ Ioc 0 b, Λ d/d) ≤ 2*L b := by
  have hc (d : ℕ) (hd : d ∈ Ioc 0 b) :
      (b:ℝ) * (Λ d/d) ≤ 2*(((b/d:ℕ):ℝ)*Λ d) := by
    obtain ⟨hp,he⟩ := mem_Ioc.mp hd
    have hq : 1 ≤ b/d := Nat.div_pos he hp
    have h : b ≤ 2*(b/d)*d := by
      have hm := Nat.mul_le_mul_right d hq
      have := Nat.mod_lt b hp
      have := Nat.div_add_mod' b d
      rw [mul_assoc]
      omega
    have hx : (b:ℝ)/d ≤ 2*((b/d:ℕ):ℝ) := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast h)
    calc
      _ = (b:ℝ)/d * Λ d := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hx vonMangoldt_nonneg).trans_eq (by ring)
  have he : (∑ d ∈ Ioc 0 b, ((b/d:ℕ):ℝ)*Λ d) = ∑ m ∈ Ioc 0 b, L m := by
    symm
    calc
      _ = ∑ m ∈ Ioc 0 b, D (Ioc 0 b) (fun d => Λ d) m :=
        sum_congr rfl (fun i hi => (d_all (mem_Ioc.mp hi).1 (mem_Ioc.mp hi).2).symm)
      _ = _ := by
        unfold D
        rw [sum_comm]
        apply sum_congr rfl
        intro d _
        rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div]
  have hv : (∑ m ∈ Ioc 0 b, L m) ≤ b*L b := by
    refine (sum_le_card_nsmul _ _ (L b) (fun m hm => ?_)).trans_eq (by simp [nsmul_eq_mul])
    exact Real.log_le_log (by exact_mod_cast (mem_Ioc.mp hm).1)
      (by exact_mod_cast (mem_Ioc.mp hm).2)
  have he' := sum_le_sum hc
  rw [← mul_sum,← mul_sum,he] at he'
  exact le_of_mul_le_mul_left (he'.trans ((mul_le_mul_of_nonneg_left hv
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))) (by positivity : (0:ℝ) < b)

/- For a prime power the mean over shifts has only one rounding error. -/
def red (h d : ℕ) : ℝ := if h.Coprime d then (d.totient:ℝ)⁻¹ else 0
def bias (H d : ℕ) := (∑ h ∈ Ioc 0 H, red h d) - (H:ℝ)/d

set_option maxHeartbeats 1200000 in
lemma bias_formula (H : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    bias H (p^(k+1)) =
      ((H:ℝ)/p - ((H/p:ℕ):ℝ)) / ((p^(k+1)).totient:ℝ) := by
  have e : (∑ h ∈ Ioc 0 H, red h (p^(k+1))) =
      ((H:ℝ)-((H/p:ℕ):ℝ)) * ((p^(k+1)).totient:ℝ)⁻¹ := by
    have he (h : ℕ) : red h (p^(k+1)) =
        (1-Gap17.χ p h) * ((p^(k+1)).totient:ℝ)⁻¹ := by
      have eq : h.Coprime (p^(k+1)) ↔ ¬ p ∣ h := by
        rw [Nat.coprime_pow_right_iff (Nat.succ_pos _),Nat.coprime_comm,
          hp.coprime_iff_not_dvd]
      by_cases ha : p ∣ h <;> simp [red,Gap17.χ,eq,ha]
    simp_rw [he]
    rw [← sum_mul,sum_sub_distrib,Gap17.chi_sum]
    simp
  have pp := hp.pos
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have ph : 0 < (p:ℝ)-1 := by linarith
  rw [bias,e,Nat.totient_prime_pow_succ hp]
  push_cast [Nat.cast_sub pp]
  rw [pow_succ]
  field_simp
  ring

set_option maxHeartbeats 1200000 in
lemma bias_bd (H d : ℕ) :
    |bias H d * Λ d| ≤ 2 * (Λ d/d) := by
  by_cases he : Λ d = 0
  · simp [he]
  obtain ⟨p,(_|k),hp,hk,rfl⟩ := (isPrimePow_nat_iff d).mp (vonMangoldt_ne_zero_iff.mp he)
  · omega
  have hp2 := hp.two_le
  have pp := hp.pos
  have hf : 0 < ((p^(k+1)).totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by positivity : 0 < p^(k+1))
  have hle : ((p^(k+1):ℕ):ℝ) ≤ 2*((p^(k+1)).totient:ℝ) := by
    rw [Nat.totient_prime_pow_succ hp]
    exact_mod_cast (show p^(k+1) ≤ 2*(p^k*(p-1)) by
      rw [pow_succ,mul_left_comm]
      exact Nat.mul_le_mul_left _ (by omega))
  rw [bias_formula H hp,abs_mul,abs_div,abs_of_pos hf,abs_of_nonneg vonMangoldt_nonneg]
  have e := Gap17.floor_err H pp
  rw [abs_sub_comm] at e
  calc
    _ ≤ (1/((p^(k+1)).totient:ℝ)) * Λ (p^(k+1)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right e hf.le) vonMangoldt_nonneg
    _ ≤ (2/((p^(k+1):ℕ):ℝ)) * Λ (p^(k+1)) := by
      apply mul_le_mul_of_nonneg_right _ vonMangoldt_nonneg
      exact (div_le_div_iff₀ hf (by positivity)).mpr (by rwa [one_mul])
    _ = _ := by ring

set_option maxHeartbeats 1200000 in
lemma bias_far {H d X : ℕ} (hh : 1 ≤ H) (hd : H^2 < d) (hx : d ≤ X) :
    |bias H d * Λ d| ≤ 2*(u d/d) + H*L X*(1/((d:ℝ)-1) - 1/(d:ℝ)) := by
  have hd2 : 2 ≤ d := by have := Nat.pow_le_pow_left hh 2; norm_num at this; omega
  have h2 : (2:ℝ) ≤ d := by exact_mod_cast hd2
  have h1 : (0:ℝ) < d-1 := by linarith
  have hpos : (0:ℝ) < d := by linarith
  have ht : 0 ≤ L X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have hdif : 0 ≤ 1/((d:ℝ)-1) - 1/(d:ℝ) :=
    sub_nonneg.mpr (one_div_le_one_div_of_le h1 (by linarith))
  by_cases hp : d.Prime
  · have hf : H/d = 0 := Nat.div_eq_of_lt ((Nat.le_self_pow (by decide : 2 ≠ 0) H).trans_lt hd)
    have he := bias_formula H hp 0
    rw [pow_one,Nat.totient_prime hp,Nat.cast_sub hp.pos,Nat.cast_one,hf,Nat.cast_zero,sub_zero] at he
    rw [he,vonMangoldt_apply_prime hp,show u d = 0 by simp [u,hp],zero_div,mul_zero,zero_add]
    have hlog : 0 ≤ Real.log d := Real.log_nonneg (by linarith)
    rw [abs_of_nonneg (by positivity)]
    calc
      _ = (H:ℝ)*Real.log d*(1/((d:ℝ)-1)-1/d) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.log_le_log hpos (by exact_mod_cast hx)) (by positivity)) hdif
  · rw [show u d = Λ d by simp [u,hp]]
    exact (bias_bd H d).trans (le_add_of_nonneg_right (by positivity))

lemma diff_sum {a b : ℕ} (ha : a ≤ b) :
    ∑ d ∈ Ioc a b, (1/((d:ℝ)-1)-1/d) ≤ 1/(a:ℝ) := by
  have aux (m : ℕ) (hm : a ≤ m) :
        ∑ d ∈ Ioc a m, (1/((d:ℝ)-1)-1/d) = 1/(a:ℝ) - 1/m := by
      induction m,hm using Nat.le_induction with
      | base => rw [Finset.Ioc_self, sum_empty, sub_self]
      | succ m h ih =>
        rw [sum_Ioc_succ_top h,ih]
        push_cast
        ring
  rw [aux b ha]
  exact sub_le_self _ (by positivity)

lemma logs {a C : ℝ} (ha : 0 < a) (d : ℕ) :
    ∀ᶠ x : ℝ in atTop, C*(Real.log x)^d ≤ x^a := by
  have he := ((Real.tendsto_exp_div_pow_atTop d).comp
    (Real.tendsto_log_atTop.const_mul_atTop ha)).eventually_ge_atTop (C/a^d)
  filter_upwards [he,eventually_gt_atTop 1] with x h hx
  have hl := Real.log_pos hx
  change C/a^d ≤ Real.exp (a*Real.log x)/(a*Real.log x)^d at h
  rw [mul_pow,mul_comm a (Real.log x),← Real.rpow_def_of_pos (by positivity)] at h
  field_simp at h
  exact h

structure Reg (X H : ℕ) (t : ℝ) : Prop extends Gap17.Good X H t where
  hx : 3 ≤ X
  ll : 1 ≤ L X
  ell : 1 ≤ Real.log (2*L X)
  low : t*L X ≤ 2*H
  hs : H^2 ≤ y X
  roomy : (H:ℝ)*L X^4 ≤ Real.sqrt (y X)

set_option maxHeartbeats 1200000 in
lemma reg {t : ℝ} (ht : 0 < t) : ∀ᶠ X : ℕ in atTop, Reg X ⌊t*L X⌋₊ t := by
  have ht' := logs (C := 2*t) (by norm_num : (0:ℝ)<1/6) 5
  have hv : ∀ᶠ X : ℕ in atTop, 2*t*L X^5 ≤ (X:ℝ)^((1:ℝ)/6) :=
    tendsto_natCast_atTop_atTop.eventually ht'
  filter_upwards [Gap17.good ht,eventually_ge_atTop 3,Gap17.log_grows.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp
      (Gap17.log_grows.const_mul_atTop (by norm_num : (0:ℝ) < 2))).eventually_ge_atTop 1,
    hv] with X g hx hl he hb
  change 1 ≤ L X at hl
  let H := ⌊t*L X⌋₊
  have hH : (2:ℝ) ≤ H := by exact_mod_cast g.h2
  have hY : (1:ℝ) ≤ y X := by exact_mod_cast (show 1 ≤ y X from ypos (by omega))
  have he' : (X:ℝ) ≤ (2*(y X:ℝ))^3 := by
    have hn : X < (y X+1)^3 := lt_of_not_ge (fun h => by have := yiff.mpr h; omega)
    exact_mod_cast hn.le.trans (Nat.pow_le_pow_left (by have := ypos (by omega : 0 < X); omega :
      y X + 1 ≤ 2*y X) _)
  have hu : (X:ℝ)^((1:ℝ)/6) ≤ 2*Real.sqrt (y X) := by
    refine le_of_pow_le_pow_left₀ (by decide : (6:ℕ) ≠ 0) (by positivity) ?_
    rw [← Real.rpow_mul_natCast (by positivity),show (1:ℝ)/6*↑(6:ℕ) = 1 by norm_num,
      Real.rpow_one,mul_pow,show Real.sqrt (y X)^6 = (y X:ℝ)^3 by
        rw [show 6 = 2*3 by decide,pow_mul,Real.sq_sqrt (by positivity)]]
    rw [mul_pow] at he'
    exact he'.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have hroom : (H:ℝ)*L X^4 ≤ Real.sqrt (y X) := by
    have he'' : (H:ℝ)*L X^4 ≤ t*L X*L X^4 :=
      mul_le_mul_of_nonneg_right g.hle (by positivity)
    linarith
  refine ⟨g,hx,hl,he,?_,?_,hroom⟩
  · have hf := Nat.lt_floor_add_one (t*L X)
    change t*L X ≤ 2*(H:ℝ)
    change t*L X < (H:ℝ)+1 at hf
    linarith
  · have hh : (H:ℝ) ≤ Real.sqrt (y X) :=
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)).trans hroom
    have hw := (pow_le_pow_left₀ (by positivity) hh 2).trans_eq (Real.sq_sqrt (by positivity))
    exact_mod_cast hw

def E (X : ℕ) (K : ℝ) := K * Real.sqrt X * L X ^ 2
def W (X H : ℕ) (K : ℝ) := H * (y X:ℝ) * L X * E X K

variable {X H : ℕ} {t A K : ℝ}

lemma Reg.hy (g : Reg X H t) : H ≤ y X :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans g.hs
lemma Reg.hm (g : Reg X H t) : H ≤ X := g.hy.trans (yle _)
lemma Reg.hp (g : Reg X H t) : (1:ℝ) ≤ H := by
  exact_mod_cast (show 1 ≤ H from one_le_two.trans g.h2)
lemma Reg.Xpos (g : Reg X H t) : (0:ℝ) < X := by
  exact_mod_cast (show 0 < X by have := g.hx; omega)
lemma Reg.yp (g : Reg X H t) : (1:ℝ) ≤ y X := g.hp.trans (by exact_mod_cast g.hy)
lemma Reg.ep (g : Reg X H t) (hk : 1 ≤ K) : 1 ≤ E X K := by
  have h1 : (1:ℝ) ≤ X := g.yp.trans (by exact_mod_cast yle _)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk
    (Real.one_le_sqrt.mpr h1)) (one_le_pow₀ g.ll)
lemma Reg.Lp (g : Reg X H t) : 0 < L X := g.lp

lemma Reg.big (g : Reg X H t) (hk : 1 ≤ K) : W X H K * L X ≤ K*X := by
  have hq : (y X:ℝ)*Real.sqrt (y X) ≤ Real.sqrt X := by
    have h : (y X:ℝ)^3 ≤ X := by exact_mod_cast (yiff.mp (le_refl (y X)))
    have he := Real.sqrt_le_sqrt h
    rwa [pow_succ,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)] at he
  have hp : 0 ≤ K := by linarith
  calc
    _ = K * Real.sqrt X * ((y X:ℝ)*((H:ℝ)*L X^4)) := by unfold W E; ring
    _ ≤ K * Real.sqrt X * Real.sqrt X :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left g.roomy (by positivity)).trans hq)
        (by positivity)
    _ = _ := by rw [mul_assoc,Real.mul_self_sqrt (by positivity)]

lemma Reg.win (g : Reg X H t) (hk : 1 ≤ K) : W X H K ≤ 2*K*n X := by
  have hp : 0 ≤ K := by linarith
  exact le_of_mul_le_mul_right ((g.big hk).trans
    ((mul_le_mul_of_nonneg_left g.nl hp).trans_eq (by change K*(2*n X*L X) = _; ring))) g.Lp

lemma Reg.wix (g : Reg X H t) (hk : 1 ≤ K) : W X H K ≤ K*X := by
  have hl := g.Lp
  have he := g.ep hk
  exact (le_mul_of_one_le_right (by unfold W; positivity) g.ll).trans (g.big hk)

lemma Reg.edge (g : Reg X H t) (hk : 1 ≤ K) : (H:ℝ)*(H*L X) ≤ W X H K := by
  have hl := g.Lp
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by exact_mod_cast g.hy : (H:ℝ) ≤ y X) (by positivity)) hl.le).trans
    (le_mul_of_one_le_right (by positivity) (g.ep hk))

lemma Reg.ele (g : Reg X H t) (hk : 1 ≤ K) : E X K ≤ W X H K := by
  have he := g.ep hk
  exact le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le g.hp g.yp) g.ll)

def bias_sum (X H : ℕ) :=
  ∑ d ∈ Ioc 0 (y X), bias H d * Λ d

set_option maxHeartbeats 1200000 in
lemma bias_total (g : Reg X H t) (ha : Proper A) :
    |bias_sum X H| ≤ 8*(|Real.log t|+Real.log (2*L X)) + (8*A+2/t) := by
  have ht := g.tp
  have hl := g.Lp
  have hh := g.hp
  have hH : (0:ℝ) < H := by linarith
  have hp : 0 < H := by exact_mod_cast hH
  have hL : L (H^2) ≤ 2*(|Real.log t|+Real.log (2*L X)) := by
    have ht' : (H:ℝ) ≤ t*(2*L X) := g.hle.trans (by
      change t*L X ≤ t*(2*L X); nlinarith)
    have h := Real.log_le_log hH ht'
    rw [Real.log_mul ht.ne' (by positivity)] at h
    unfold L
    rw [Nat.cast_pow,Real.log_pow]
    change ↑(2:ℕ)*Real.log H ≤ 2*(|Real.log t|+Real.log (2*L X))
    push_cast
    linarith [le_abs_self (Real.log t)]
  have hI : ∑ d ∈ Ioc 0 (H^2), |bias H d * Λ d| ≤ 8*(|Real.log t|+Real.log (2*L X)) := by
    refine (sum_le_sum (fun d _ => bias_bd H d)).trans ?_
    rw [← mul_sum]
    linarith [log_div_sum (pow_pos hp 2)]
  have hII : ∑ d ∈ Ioc (H^2) (y X), |bias H d * Λ d| ≤ 8*A+2/t := by
    refine (sum_le_sum (fun d hd => bias_far hp (mem_Ioc.mp hd).1
      ((mem_Ioc.mp hd).2.trans (yle X)))).trans ?_
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    apply add_le_add
    · have hu := tail_bound ha (y X) (pow_pos hp 2)
      rw [Nat.cast_pow,Real.sqrt_sq (by positivity)] at hu
      have hA := ha.1
      have : 4*A/H ≤ 4*A := div_le_self (by positivity) hh
      linarith
    · refine (mul_le_mul_of_nonneg_left (diff_sum g.hs) (by positivity)).trans ?_
      rw [Nat.cast_pow]
      field_simp
      nlinarith [g.low]
  unfold bias_sum
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← sum_Ioc_consecutive _ (Nat.zero_le _) g.hs]
  exact add_le_add hI hII

set_option maxHeartbeats 1200000 in
lemma tail_delta (g : Reg X H t) (ha : Proper A) :
    |Δ X H (tail X)| ≤ 24*A := by
  let T := ∑ m ∈ J X, tail X m
  have hT : 0 ≤ T := sum_nonneg (fun m _ => tailpos _ _)
  have hu : T ≤ 2*(X:ℝ)*(4*A/Real.sqrt (y X)) :=
    (D_le u un).trans (mul_le_mul_of_nonneg_left
      (tail_bound ha (2*X) (ypos (by have := g.hx; omega))) (by positivity))
  have hs : strip X H (tail X) ≤ H*T := by
    unfold strip
    refine (sum_le_card_nsmul _ _ T (fun h hh => ?_)).trans_eq (by simp [nsmul_eq_mul])
    rw [← sum_filter]
    let S := (P X).filter (fun q => X+h < q)
    have inj : Set.InjOn (fun q : ℕ => q-h) S := by
      intro q hq r hr e
      have := (mem_filter.mp hq).2
      have := (mem_filter.mp hr).2
      dsimp at e
      omega
    have he : S.image (fun q => q-h) ⊆ J X := by
      intro m hm
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
      obtain ⟨e,r⟩ := mem_filter.mp hq
      have := wp e
      exact mem_Ioc.mpr (by omega)
    rw [← sum_image inj]
    exact sum_le_sum_of_subset_of_nonneg he (fun m _ _ => tailpos _ _)
  have hp : 0 ≤ strip X H (tail X) := by
    unfold strip
    refine sum_nonneg (fun h _ => sum_nonneg (fun q _ => ?_))
    split
    · exact tailpos _ _
    · exact le_rfl
  have hn := g.npos
  have hx := g.Xpos
  have hl := g.Lp
  have hy := g.yp
  have hv : 0 < Real.sqrt (y X) := by
    have : (0:ℝ) < y X := by linarith
    positivity
  have hh : (H:ℝ)*L X ≤ Real.sqrt (y X) :=
    (mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ g.ll (by decide : 1 ≤ 4)) (Nat.cast_nonneg H)).trans g.roomy
  have hh' : (H:ℝ) ≤ Real.sqrt (y X) :=
    (le_mul_of_one_le_right (by positivity) g.ll).trans hh
  have hA := ha.1
  unfold Δ
  refine (abs_sub _ _).trans ?_
  change |strip X H (tail X)/n X| + |H*(T/X)| ≤ _
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  have e : (H:ℝ)*T/n X ≤ 16*A := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity))
      hn.le).trans ?_
    have hm : (H:ℝ)*X ≤ 2*n X*Real.sqrt (y X) := calc
      _ ≤ H*(2*n X*L X) := mul_le_mul_of_nonneg_left g.nl (by positivity)
      _ = 2*n X*(H*L X) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
    field_simp
    nlinarith
  have e' : (H:ℝ)*(T/X) ≤ 8*A := by
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu hx.le)
      (Nat.cast_nonneg H)).trans ?_
    field_simp
    linarith
  linarith [div_le_div_of_nonneg_right hs hn.le]

/- One uniform bound on initial intervals suffices for both Abel transforms. -/
def Prog (K : ℝ) := ∀ X : ℕ, 3 ≤ X → 1 ≤ L X → ∀ d : ℕ, 0 < d → d ≤ X →
    ∀ a s : ℕ, X ≤ s → s ≤ 2*X →
    |(∑ j ∈ Ioc X s, if j % d = a % d then v j else 0) -
        ((s:ℝ)-X)*red a d| ≤ E X K

set_option maxHeartbeats 1200000 in
lemma prog_ex (G : Goldbach.GRH) (ha : Proper A) :
    ∃ K : ℝ, 1 ≤ K ∧ Prog K := by
  obtain ⟨c,hc,h⟩ := Conjectures.Goldbach.GrhProgressionError G
  have hA := ha.1
  let K := 64*c + 2*A + 1
  have hk : 1 ≤ K := by unfold K; linarith
  refine ⟨K,hk,?_⟩
  intro X hx hl d hd hx' a s h1 h2
  have xp : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hsq (m : ℕ) (hm : m ≤ 2*X) : Real.sqrt m ≤ 2*Real.sqrt X := by
    rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2),← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt
    have hh : (m:ℝ) ≤ 2*X := by exact_mod_cast hm
    linarith
  by_cases he : a.Coprime d
  · let w := fun j : ℕ => if j % d = a % d then Λ j else 0
    have e (m : ℕ) (lo : X ≤ m) (hi : m ≤ 2*X) :
        |(∑ j ∈ range (m+1), w j) - (m:ℝ)/d.totient| ≤ 32*c*Real.sqrt X*L X^2 := by
      have z := h d a m hd he (by omega)
      rw [sum_filter] at z
      refine z.trans ?_
      have m1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      have d1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hd)
      have e1 : (1:ℝ) ≤ 2*d*m := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) d1) m1
      have e2 : Real.log (2*d*(m:ℝ)) ≤ 4*L X := by
        have hf : Real.log (2*d*(m:ℝ)) ≤ Real.log (2*X*(2*X:ℝ)) :=
          Real.log_le_log (by linarith) (by gcongr; exact_mod_cast hi)
        rw [Real.log_mul (by positivity : (2:ℝ)*X ≠ 0) (by positivity : (2:ℝ)*X ≠ 0),
          Real.log_mul (by norm_num : (2:ℝ) ≠ 0) xp.ne'] at hf
        unfold L at *
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
      have eh := mul_le_mul (mul_le_mul_of_nonneg_left (hsq m hi) hc.le)
        (pow_le_pow_left₀ (Real.log_nonneg e1) e2 2) (sq_nonneg _) (by positivity)
      exact eh.trans_eq (by ring)
    have ew : |(∑ j ∈ Ioc X s, w j) - ((s:ℝ)-X)/d.totient| ≤
          64*c*Real.sqrt X*L X^2 := by
      have hu := sum_range_add_sum_Ico w (Nat.succ_le_succ h1)
      rw [show Ico (X+1) (s+1) = Ioc X s by ext; simp] at hu
      rw [show (∑ j ∈ Ioc X s, w j) - ((s:ℝ)-X)/d.totient =
          ((∑ j ∈ range (s+1), w j) - (s:ℝ)/d.totient) -
          ((∑ j ∈ range (X+1), w j) - (X:ℝ)/d.totient) by
            rw [← hu]; ring]
      exact (abs_sub _ _).trans ((add_le_add (e s h1 h2) (e X le_rfl (by omega))).trans_eq (by ring))
    let f := fun j : ℕ => if j % d = a % d then v j else 0
    have hv : |(∑ j ∈ Ioc X s, f j) - (∑ j ∈ Ioc X s, w j)| ≤ 2*A*Real.sqrt X*L X^2 := by
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have ht (j : ℕ) : |f j - w j| ≤ u j := by
        dsimp [f,w]
        split
        · rw [← uv,show v j - (u j + v j) = -u j by ring,abs_neg,abs_of_nonneg (un _)]
        · simpa using un j
      refine (sum_le_sum (fun j _ => ht j)).trans ?_
      refine (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (Nat.zero_le _))
        (fun j _ _ => un j)).trans ((ha.2 _).trans ?_)
      refine (mul_le_mul_of_nonneg_left (hsq s h2) hA.le).trans ?_
      rw [← mul_assoc,mul_comm A 2]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)
    rw [red,ite_eq_left he,← div_eq_mul_inv]
    refine (abs_sub_le _ (∑ j ∈ Ioc X s, w j) _).trans ((add_le_add hv ew).trans ?_)
    unfold E K
    have z0 : 0 ≤ Real.sqrt X*L X^2 := by positivity
    linarith
  · have hz : (∑ j ∈ Ioc X s, if j % d = a % d then v j else 0) = 0 := by
      apply sum_eq_zero
      intro j hj
      split
      next hh =>
        unfold v
        rw [ite_eq_right]
        intro hjp
        have hjd := hx'.trans_lt (mem_Ioc.mp hj).1
        have hjc : Nat.Coprime j d := hjp.coprime_iff_not_dvd.mpr
          (fun dv => not_le.mpr hjd (Nat.le_of_dvd hd dv))
        apply he
        rw [Nat.Coprime,← Nat.ModEq.gcd_eq (show j ≡ a [MOD d] from hh)]
        exact hjc
      · rfl
    rw [hz,red,ite_eq_right he,mul_zero,sub_zero,abs_zero]
    have kp : 0 < K := by linarith
    unfold E
    positivity

lemma unweighted (g : Reg X H t) (hK : Prog K) {s : ℕ} (hs : X ≤ s) (hb : s ≤ 2*X) :
    |(∑ j ∈ Ioc X s, v j) - ((s:ℝ)-X)| ≤ E X K := by
  simpa [red,Nat.mod_one] using hK X g.hx g.ll 1 one_pos (by have := g.hx; omega) 0 s hs hb

lemma diag (g : Reg X H t) (hK : Prog K) :
    |(∑ j ∈ J X, v j) - X| ≤ E X K := by
  simpa [J,two_mul] using unweighted g hK (s := 2*X) (by omega) le_rfl

lemma log_in (g : Reg X H t) {q : ℕ} (hq : q ∈ J X) :
    L X ≤ L q ∧ L q ≤ L X+1 := by
  have hx := g.Xpos
  have h1 : (X:ℝ) ≤ q := by exact_mod_cast (mem_Ioc.mp hq).1.le
  have h2 : (q:ℝ) ≤ 2*X := by exact_mod_cast (mem_Ioc.mp hq).2
  have z := Real.log_le_log (hx.trans_le h1) h2
  rw [Real.log_mul (by norm_num) hx.ne'] at z
  exact ⟨Real.log_le_log hx h1,by unfold L; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]⟩

lemma red_bound {d : ℕ} (hd : 0 < d) (a : ℕ) : |red a d| ≤ 1 := by
  unfold red
  split
  · rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ d.totient from
      Nat.totient_pos.mpr hd))
  · norm_num

def hits (X h d : ℕ) := ∑ q ∈ P X, if d ∣ q-h then (1:ℝ) else 0

set_option maxHeartbeats 1200000 in
lemma prog_hits (g : Reg X H t) (hk : 1 ≤ K) (hK : Prog K) {h d : ℕ}
    (hh : h ≤ H) (hd : 0 < d) (hd' : d ≤ y X) :
    |hits X h d - n X * red h d| ≤ 2*E X K := by
  let f := fun j : ℕ => (if j % d = h % d then v j else 0) - v j * red h d
  have hf (s : ℕ) (h1 : X ≤ s) (h2 : s ≤ 2*X) :
      |∑ j ∈ Ioc X s, f j| ≤ 2*E X K := by
    have z := hK X g.hx g.ll d hd (hd'.trans (yle _)) h s h1 h2
    have e : |(∑ j ∈ Ioc X s, v j)*red h d - ((s:ℝ)-X)*red h d| ≤ E X K := by
      rw [← sub_mul,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (red_bound hd h)).trans (unweighted g hK h1 h2)
    unfold f
    rw [sum_sub_distrib,← sum_mul]
    refine (abs_sub_le _ (((s:ℝ)-X)*red h d) _).trans ?_
    rw [abs_sub_comm (((s:ℝ)-X)*red h d),two_mul]
    exact add_le_add z e
  have ep : 0 ≤ 2*E X K := by linarith [g.ep hk]
  have hle : |∑ j ∈ J X, f j * (L j)⁻¹| ≤ 2*E X K := by
    refine abel ep f (fun j => (L j)⁻¹) hf (fun j hj => ?_) (fun j h1 h2 => ?_)
    · have h0 := g.ll.trans (log_in g hj).1
      exact ⟨inv_nonneg.mpr (by linarith),inv_le_one_of_one_le₀ h0⟩
    · apply inv_anti₀ (g.Lp.trans_le (log_in g (mem_Ioc.mpr ⟨h1,h2.le⟩)).1)
      exact Real.log_le_log (by exact_mod_cast (show 0 < j by omega))
        (by exact_mod_cast (Nat.le_succ j))
  refine le_trans (le_of_eq (congrArg (fun x : ℝ => |x|) ?_)) hle
  have hw : n X * red h d = ∑ _ ∈ P X, red h d := by simp [n]
  rw [hits,hw,← sum_sub_distrib,P,sum_filter]
  apply sum_congr rfl
  intro j hj
  have hj' : h ≤ j := hh.trans (g.hm.trans (mem_Ioc.mp hj).1.le)
  have dv : d ∣ j-h ↔ j % d = h % d := (Nat.modEq_iff_dvd' hj').symm.trans eq_comm
  have hl := g.Lp.trans_le (log_in g hj).1
  simp only [f,v]
  by_cases hp : j.Prime <;> by_cases h0 : d ∣ j-h <;>
    simp [hp,h0,← dv] <;> field_simp

set_option maxHeartbeats 1200000 in
lemma boundary (g : Reg X H t) (w : ℕ → ℝ)
    (hw : ∀ m, 0 < m → m ≤ 2*X → |w m| ≤ 2*L X) :
    |strip X H w - full X H w| ≤ 2*((H:ℝ)*(H*L X)) := by
  unfold strip full
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ ((H:ℝ)*(2*L X)) (fun h hh => ?_)).trans_eq
    (by simp [nsmul_eq_mul]; ring)
  let S := (P X).filter (fun q => q ≤ X+h)
  have h1 := (mem_Ioc.mp hh).2
  have he : S ⊆ Ioc X (X+h) := by
    intro q hq
    exact mem_Ioc.mpr ⟨(wp (mem_filter.mp hq).1).1,(mem_filter.mp hq).2⟩
  have hc : S.card ≤ H := (card_le_card he).trans (by simpa using h1)
  have hz : ((∑ q ∈ P X, if X+h < q then w (q-h) else 0) -
      ∑ q ∈ P X, w (q-h)) = -(∑ q ∈ S, w (q-h)) := by
    unfold S
    rw [sum_filter,← sum_sub_distrib,← sum_neg_distrib]
    exact sum_congr rfl (fun q _ => by split_ifs <;> first | omega | simp)
  rw [hz,abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2*L X)
    (fun q hq => ?_)).trans ?_)
  · have := wp (mem_filter.mp hq).1
    have := g.hm
    exact hw _ (by omega) (by omega)
  · rw [nsmul_eq_mul]
    have := g.Lp
    gcongr

lemma boundary_log (g : Reg X H t) {m : ℕ} (hm : 0 < m) (hm' : m ≤ 2*X) :
    0 ≤ L m ∧ L m ≤ 2*L X := by
  have hx := g.Xpos
  have e := Real.log_le_log (by exact_mod_cast hm : (0:ℝ) < m)
    (by exact_mod_cast hm' : (m:ℝ) ≤ 2*X)
  rw [Real.log_mul (by norm_num) hx.ne'] at e
  have hl := g.ll
  unfold L at *
  exact ⟨Real.log_nonneg (by exact_mod_cast (show 1 ≤ m from hm)), by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]⟩

lemma divisor_error (X : ℕ) {d : ℕ} (hd : 0 < d) :
    |(((2*X/d:ℕ):ℝ)-((X/d:ℕ):ℝ)) - (X:ℝ)/d| ≤ 2 := by
  have he := Gap17.floor_err (2*X) hd
  push_cast at he
  rw [show (((2*X/d:ℕ):ℝ)-((X/d:ℕ):ℝ)) - (X:ℝ)/d =
    (((2*X/d:ℕ):ℝ) - 2*X/d) - (((X/d:ℕ):ℝ)-(X:ℝ)/d) by ring]
  exact (abs_sub _ _).trans ((add_le_add he (Gap17.floor_err X hd)).trans (by norm_num))

def local_bias (X h : ℕ) :=
  ∑ d ∈ Ioc 0 (y X), (red h d - 1/d)*Λ d

set_option maxHeartbeats 1200000 in
lemma small_ap (g : Reg X H t) (hk : 1 ≤ K) (hK : Prog K)
    {h : ℕ} (hh : h ≤ H) :
    |(∑ q ∈ P X, small X (q-h))/n X - (∑ m ∈ J X, small X m)/X - local_bias X h| ≤
    (y X:ℝ) * ((2*E X K/n X+2/X)*L X) := by
  have hn := g.npos
  have hx := g.Xpos
  unfold small D local_bias
  rw [sum_comm,sum_comm (s := J X),sum_div,sum_div,← sum_sub_distrib,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _
    ((2*E X K/n X+2/X)*L X) (fun d hd => ?_)).trans_eq (by simp [nsmul_eq_mul]))
  obtain ⟨hd1,hd2⟩ := mem_Ioc.mp hd
  have he : (∑ q ∈ P X, if d ∣ q-h then Λ d else 0) = hits X h d * Λ d := by
    unfold hits
    rw [sum_mul]
    simp [ite_mul]
  rw [d_sum,he]
  let z := ((2*X/d:ℕ):ℝ)-((X/d:ℕ):ℝ)
  rw [show hits X h d * Λ d/n X - z * Λ d/X - (red h d - 1/d)*Λ d =
      ((hits X h d - n X * red h d)/n X - (z - (X:ℝ)/d)/X)*Λ d by
        field_simp; ring,abs_mul,abs_of_nonneg vonMangoldt_nonneg]
  have hd3 := hd2.trans (yle _)
  have hl : Λ d ≤ L X := vonMangoldt_le_log.trans
    (Real.log_le_log (by exact_mod_cast hd1) (by exact_mod_cast hd3))
  have ep := g.ep hk
  refine mul_le_mul ((abs_sub _ _).trans ?_) hl vonMangoldt_nonneg (by positivity)
  rw [abs_div,abs_div,abs_of_pos hn,abs_of_pos hx]
  exact add_le_add (div_le_div_of_nonneg_right (prog_hits g hk hK hh hd1 hd2) hn.le)
    (div_le_div_of_nonneg_right (divisor_error X hd1) hx.le)

set_option maxHeartbeats 1200000 in
lemma small_delta (g : Reg X H t) (hk : 1 ≤ K) (hK : Prog K) :
    |Δ X H (small X) - bias_sum X H| ≤ 10*K := by
  have hn := g.npos
  have hx := g.Xpos
  have hl := g.Lp
  have he : (∑ h ∈ Ioc 0 H, local_bias X h) = bias_sum X H := by
    unfold local_bias bias_sum bias
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    rw [← sum_mul,sum_sub_distrib]
    simp [nsmul_eq_mul,div_eq_mul_inv]
  have hw : (H:ℝ)*(y X * ((2*E X K/n X + 2/X)*L X)) ≤ 6*K := by
    have h1 := (div_le_iff₀ hn).mpr (g.win hk)
    have h2 : (H:ℝ)*y X*L X/X ≤ K := (div_le_iff₀ hx).mpr
      ((le_mul_of_one_le_right (by positivity) (g.ep hk)).trans (g.wix hk))
    calc
      _ = 2*(W X H K/n X) + 2*((H:ℝ)*y X*L X/X) := by unfold W; ring
      _ ≤ _ := by linarith
  have ht : |full X H (small X)/n X - (H:ℝ)*((∑ m ∈ J X, small X m)/X) -
      bias_sum X H| ≤ 6*K := by
    rw [full,sum_div,show (H:ℝ)*((∑ m ∈ J X, small X m)/X) =
        ∑ _ ∈ Ioc 0 H, ((∑ m ∈ J X, small X m)/X) by simp,
      ← sum_sub_distrib,← he,← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _
      (fun i hi => small_ap g hk hK (mem_Ioc.mp hi).2)).trans (by simpa [nsmul_eq_mul] using hw))
  have hb := boundary g (small X) (fun m hm he => by
    rw [abs_of_nonneg (small_range hm X).1]
    exact (small_range hm X).2.trans (boundary_log g hm he).2)
  have hu : |(strip X H (small X)-full X H (small X))/n X| ≤ 4*K := by
    rw [abs_div,abs_of_pos hn,div_le_iff₀ hn]
    linarith [(g.edge hk).trans (g.win hk)]
  unfold Δ
  rw [show strip X H (small X)/n X = (strip X H (small X)-full X H (small X))/n X +
    full X H (small X)/n X by ring,add_sub_assoc,add_sub_assoc]
  exact (abs_add_le _ _).trans ((add_le_add hu ht).trans_eq (by ring))

set_option maxHeartbeats 1200000 in
lemma reg_prime (g : Reg X H t) (hk : 1 ≤ K) (hK : Prog K) :
    |Δ X H v - ((C X H:ℝ)/n X * L X - H)| ≤ Real.sqrt (Gap17.A2 t) + K := by
  have hn := g.npos
  have hx := g.Xpos
  have hp := g.hx
  have h0 : |(strip X H v - (C X H:ℝ)*L X)/n X| ≤ Real.sqrt (Gap17.A2 t) := by
    have hm : (C X H:ℝ)/n X ≤ Real.sqrt (Gap17.A2 t) := by
      rw [Gap17.freq]
      have he : Gap17.f X H ^2 ≤ Gap17.A2 t := by
        exact (Gap17.cs (Ioc 0 H) (Gap17.a X)).trans (by simpa using Gap17.pair_moment g.toGood)
      exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans
        (Real.sqrt_le_sqrt he))
    rw [abs_div,abs_of_pos hn]
    exact (div_le_div_of_nonneg_right (prime_strip (by omega)) hn.le).trans hm
  have h1 : |(H:ℝ)*((∑ m ∈ J X, v m) - X)/X| ≤ K := by
    rw [abs_div,abs_of_pos hx,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),div_le_iff₀ hx]
    have h2 : (H:ℝ) ≤ H*y X*L X :=
      (le_mul_of_one_le_right (by positivity) g.yp).trans
        (le_mul_of_one_le_right (by positivity) g.ll)
    exact (mul_le_mul h2 (diag g hK) (abs_nonneg _) (by have := g.Lp; positivity)).trans (g.wix hk)
  unfold Δ
  refine le_trans (le_of_eq (congrArg (fun x : ℝ => |x|) ?_))
    ((abs_sub _ _).trans (add_le_add h0 h1))
  field_simp
  ring

def scatter (X j : ℕ) : ℝ := (if j.Prime then L X else 0) - n X*L X/X

set_option maxHeartbeats 1200000 in
lemma prime_mass (g : Reg X H t) (hK : Prog K) {s : ℕ} (ha : X ≤ s) (hb : s ≤ 2*X) :
    |(∑ j ∈ Ioc X s, if j.Prime then L X else 0) - ((s:ℝ)-X)| ≤ n X + E X K := by
  have h := unweighted g hK ha hb
  refine (abs_sub_le _ (∑ j ∈ Ioc X s, v j) _).trans (add_le_add ?_ h)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have e : (Ioc X s).filter Nat.Prime ⊆ P X := filter_subset_filter _
    (Ioc_subset_Ioc_right hb)
  have h0 : (∑ j ∈ Ioc X s, if j.Prime then (1:ℝ) else 0) ≤ n X := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,n]
    exact_mod_cast card_le_card e
  refine (sum_le_sum (fun j hj => ?_)).trans h0
  have h1 := log_in g (Ioc_subset_Ioc_right hb hj)
  unfold v
  split
  · rw [abs_le]
    constructor <;> linarith [h1.1,h1.2]
  · simp

lemma scatter_sum (X : ℕ) (w : ℕ → ℝ) :
    ∑ j ∈ J X, scatter X j * w j =
      L X * (∑ q ∈ P X, w q) - n X * L X/X*(∑ j ∈ J X, w j) := by
  unfold scatter P J
  simp_rw [sub_mul,sum_sub_distrib,ite_mul,zero_mul]
  rw [sum_filter,mul_sum,mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  split <;> simp

set_option maxHeartbeats 1200000 in
lemma flat_scatter (g : Reg X H t) (hk : 1 ≤ K) (hK : Prog K) :
    |(∑ q ∈ P X, L q)/n X - (∑ m ∈ J X, L m)/X| ≤ (2+4*K)/L X := by
  have hn := g.npos
  have hx := g.Xpos
  have hl := g.Lp
  have hp : 0 < E X K := by linarith [g.ep hk]
  have hu : |n X*L X - X| ≤ n X + E X K := by
    have e := prime_mass g hK (s := 2*X) (by omega) le_rfl
    rw [← sum_filter,sum_const,nsmul_eq_mul] at e
    push_cast at e
    rw [show 2*(X:ℝ)-X = X by ring] at e
    exact e
  have he (s : ℕ) (h1 : X ≤ s) (h2 : s ≤ 2*X) :
      |∑ j ∈ Ioc X s, scatter X j| ≤ 2*(n X + E X K) := by
    have hh : (s:ℝ)-X ≤ X := by
      have he : (s:ℝ) ≤ 2*X := by exact_mod_cast h2
      linarith
    have hc : |((s:ℝ)-X) - ((s:ℝ)-X)*(n X*L X/X)| ≤ n X + E X K := by
      rw [show ((s:ℝ)-X) - ((s:ℝ)-X)*(n X*L X/X) =
          (X-n X*L X)*(((s:ℝ)-X)/X) by field_simp,
        abs_mul,abs_sub_comm,abs_of_nonneg
          (div_nonneg (sub_nonneg.mpr (by exact_mod_cast h1)) hx.le)]
      exact (mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hx).mpr hh)).trans hu
    unfold scatter
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.cast_sub h1,two_mul]
    exact (abs_sub_le _ ((s:ℝ)-X) _).trans (add_le_add (prime_mass g hK h1 h2) hc)
  have ha : |∑ j ∈ J X, scatter X j * (L X+1-L j)| ≤ 2*(n X + E X K) := by
    refine abel (by positivity) _ _ he (fun j hj => ?_) (fun j h1 h2 => ?_)
    · obtain ⟨a,b⟩ := log_in g hj
      constructor <;> linarith
    · exact sub_le_sub_left (Real.log_le_log (by exact_mod_cast (show 0 < j by omega))
        (by exact_mod_cast (Nat.le_succ j))) _
  have hz : (∑ j ∈ J X, scatter X j) = 0 := by
    unfold scatter
    rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,jc]
    change n X*L X - X*(n X*L X/X) = 0
    field_simp; ring
  simp_rw [mul_sub,sum_sub_distrib] at ha
  rw [← sum_mul,hz,zero_mul,zero_sub,abs_neg,scatter_sum] at ha
  have eb : E X K ≤ 2*K*n X := (g.ele hk).trans (g.win hk)
  apply le_of_mul_le_mul_right _ (mul_pos hn hl)
  rw [← abs_of_pos (mul_pos hn hl),← abs_mul,abs_of_pos (mul_pos hn hl)]
  rw [show ((∑ q ∈ P X, L q)/n X - (∑ m ∈ J X, L m)/X)*(n X*L X) =
    L X * (∑ q ∈ P X, L q) - n X * L X/X*(∑ j ∈ J X, L j) by field_simp,
    show (2+4*K)/L X*(n X*L X) = 2*n X+2*(2*K*n X) by field_simp; ring]
  linarith

lemma log_variation (g : Reg X H t) {h q : ℕ} (hh : h ≤ H) (hq : X+h < q) :
    |L (q-h) - L q| ≤ (H:ℝ)/X := by
  have hx := g.Xpos
  have hq' : (X:ℝ) < ((q-h:ℕ):ℝ) := by exact_mod_cast (show X < q-h by omega)
  have hp := hx.trans hq'
  have hv : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  unfold L
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
    (Real.log_le_log hp (by exact_mod_cast Nat.sub_le q h))),← Real.log_div hv.ne' hp.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hv hp)).trans ?_
  rw [show (q:ℝ)/((q-h:ℕ):ℝ) - 1 = (h:ℝ)/((q-h:ℕ):ℝ) by
    rw [div_sub_one hp.ne',Nat.cast_sub (by omega : h ≤ q)]
    ring]
  exact div_le_div₀ (by positivity) (by exact_mod_cast hh) hx hq'.le

set_option maxHeartbeats 1200000 in
lemma log_delta (g : Reg X H t) (hk : 1 ≤ K) (hK : Prog K) :
    |Δ X H L| ≤ 5*K+t*(2+4*K) := by
  have hx := g.Xpos
  have hn := g.npos
  have hl := g.Lp
  have hd : |strip X H L - (H:ℝ)*(∑ q ∈ P X, L q)| ≤
      (H:ℝ)*(n X * (H/X)) + 2*((H:ℝ)*(H*L X)) := by
    let T := ∑ h ∈ Ioc 0 H, ∑ q ∈ P X, if X+h < q then L q else 0
    have h1 : |strip X H L - T| ≤ (H:ℝ)*(n X * (H/X)) := by
      unfold strip T
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (n X*(H/X))
        (fun h hh => ?_)).trans_eq (by simp [nsmul_eq_mul]))
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ ((H:ℝ)/X)
        (fun q _ => ?_)).trans_eq (by simp [n,nsmul_eq_mul]))
      split
      · exact log_variation g (mem_Ioc.mp hh).2 ‹_›
      · rw [sub_self,abs_zero]; positivity
    have h2 : |T - (H:ℝ)*(∑ q ∈ P X, L q)| ≤ 2*((H:ℝ)*(H*L X)) := by
      rw [show (H:ℝ)*(∑ q ∈ P X, L q) = ∑ _ ∈ Ioc 0 H, ∑ q ∈ P X, L q by simp]
      unfold T
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _
        ((H:ℝ)*(2*L X)) (fun h hh => ?_)).trans_eq (by simp [nsmul_eq_mul]; ring))
      let S := (P X).filter (fun q => q ≤ X+h)
      have he : S ⊆ Ioc X (X+h) := fun q hq => mem_Ioc.mpr
        ⟨(wp (mem_filter.mp hq).1).1,(mem_filter.mp hq).2⟩
      have hc : S.card ≤ H := (card_le_card he).trans (by simpa using (mem_Ioc.mp hh).2)
      rw [show ((∑ q ∈ P X, if X+h < q then L q else 0) - ∑ q ∈ P X, L q) =
          -(∑ q ∈ S, L q) by
            unfold S
            rw [sum_filter,← sum_sub_distrib,← sum_neg_distrib]
            exact sum_congr rfl (fun q _ => by split_ifs <;> first | omega | simp),abs_neg]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2*L X)
        (fun q hq => ?_)).trans ?_)
      · have e := wp (mem_filter.mp hq).1
        obtain ⟨z,w⟩ := boundary_log g (by omega : 0 < q) e.2.1
        rwa [abs_of_nonneg z]
      · rw [nsmul_eq_mul]
        gcongr
    exact (abs_sub_le _ T _).trans (add_le_add h1 h2)
  have hv : |(strip X H L - (H:ℝ)*(∑ q ∈ P X, L q))/n X| ≤ 5*K := by
    rw [abs_div,abs_of_pos hn]
    refine (div_le_div_of_nonneg_right hd hn.le).trans ?_
    have h0 := g.edge hk
    have h1 : (H:ℝ)*H/X ≤ K := (div_le_iff₀ hx).mpr
      ((mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) g.ll)
        (by positivity)).trans (h0.trans (g.wix hk)))
    have h2 : (H:ℝ)*(H*L X)/n X ≤ 2*K := (div_le_iff₀ hn).mpr (h0.trans (g.win hk))
    calc
      _ = (H:ℝ)*H/X + 2*((H:ℝ)*(H*L X)/n X) := by field_simp
      _ ≤ _ := by linarith
  have hm : |(H:ℝ)*((∑ q ∈ P X, L q)/n X - (∑ m ∈ J X, L m)/X)| ≤ t*(2+4*K) := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul g.hle (flat_scatter g hk hK) (abs_nonneg _)
      (mul_nonneg g.tp.le g.lp.le)).trans_eq (by change t*L X*_ = _; field_simp)
  unfold Δ
  refine le_trans (le_of_eq (congrArg (fun x : ℝ => |x|) ?_))
    ((abs_add_le _ _).trans (add_le_add hv hm))
  ring

def visibility (X H r : ℕ) :=
  ((P X).filter fun q => ∃ h ∈ gaps X H q, H < r ∧ r ∣ (q-h)).card

def target (X H : ℕ) :=
  (∑ r ∈ R X, L r * ((visibility X H r:ℝ)/n X))/L X -
    (H:ℝ)/(X*L X) * (∑ r ∈ R X, L r * (((2*X/r-X/r:ℕ)):ℝ)) +
    ((C X H:ℝ)/n X - (H:ℝ)/L X)

set_option maxHeartbeats 1200000 in
lemma single (q r : ℕ) (hr : H < r) :
    (∑ h ∈ gaps X H q, if r ∣ q-h then L r else 0) =
    if ∃ h ∈ gaps X H q, H < r ∧ r ∣ q-h then L r else 0 := by
  split
  next e =>
    obtain ⟨h,hh,_,hd⟩ := e
    rw [sum_eq_single_of_mem h hh,ite_eq_left hd]
    intro k hk hk'
    obtain ⟨h1,h2⟩ := mem_filter.mp hh
    obtain ⟨k1,k2⟩ := mem_filter.mp hk
    rw [ite_eq_right]
    intro he
    have hu : h ≡ q [MOD r] := (Nat.modEq_iff_dvd' (by omega)).mpr hd
    have hv : k ≡ q [MOD r] := (Nat.modEq_iff_dvd' (by omega)).mpr he
    exact hk' ((hv.trans hu.symm).eq_of_lt_of_lt
      ((mem_Icc.mp k1).2.trans_lt hr) ((mem_Icc.mp h1).2.trans_lt hr))
  next e =>
    exact sum_eq_zero fun i hi => ite_eq_right (fun h => e ⟨i,hi,hr,h⟩)

set_option maxHeartbeats 1200000 in
lemma visible (g : Reg X H t) : strip X H (large X) =
    ∑ r ∈ R X, L r * (visibility X H r:ℝ) := by
  have eq : strip X H (large X) =
      ∑ q ∈ P X, ∑ h ∈ gaps X H q, large X (q-h) := by
    unfold strip
    rw [sum_comm]
    have e : Icc 1 H = Ioc 0 H := by ext; simp; omega
    simp only [gaps,sum_filter,e]
  rw [eq]
  unfold large D
  simp_rw [sum_comm (t := R X)]
  apply sum_congr rfl
  intro r hr
  have hh : H < r := lt_of_not_ge (fun he =>
    not_le.mpr (mem_filter.mp hr).2.2 (yiff.mp (he.trans g.hy)))
  simp_rw [single _ _ hh]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

set_option maxHeartbeats 1200000 in
lemma target_eq (g : Reg X H t) :
    target X H = (Δ X H (large X) + ((C X H:ℝ)/n X * L X - H))/L X := by
  have e1 : (∑ r ∈ R X, L r * ((visibility X H r:ℝ)/n X)) =
      strip X H (large X)/n X := by
    rw [visible g,sum_div]
    exact sum_congr rfl (fun i _ => by ring)
  have e2 : (∑ r ∈ R X, L r * (((2*X/r-X/r:ℕ)):ℝ)) =
      ∑ m ∈ J X, large X m := by
    unfold large D
    rw [sum_comm (s := J X)]
    exact sum_congr rfl (fun i _ => by
      rw [d_sum,Nat.cast_sub (Nat.div_le_div_right (show X ≤ 2*X by omega)),mul_comm])
  have hl := g.Lp
  rw [target,e1,e2,Δ]
  field_simp

def cost (A K t : ℝ) :=
  16*K+t*(2+4*K)+32*A+8*|Real.log t|+2/t+Real.sqrt (Gap17.A2 t)

set_option maxHeartbeats 1200000 in
lemma main (g : Reg X H t) (ha : Proper A) (hk : 1 ≤ K) (hK : Prog K) :
    |target X H| ≤ (cost A K t+8)*Real.log (2*L X)/L X := by
  have ht := g.tp
  have hA := ha.1
  have hK' : 0 < K := by linarith
  have hc : 0 < cost A K t := by unfold cost; positivity
  have bound : |Δ X H (large X) + ((C X H:ℝ)/n X * L X - H)| ≤
      cost A K t + 8*Real.log (2*L X) := by
    have h1 := abs_le.mp (log_delta g hk hK)
    have h2 := abs_le.mp (tail_delta g ha)
    have h3 := abs_le.mp (small_delta g hk hK)
    have h4 := abs_le.mp (reg_prime g hk hK)
    have h5 := abs_le.mp (bias_total g ha)
    unfold cost
    rw [abs_le]
    constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,
      Delta_parts X H]
  rw [target_eq g,abs_div,abs_of_pos g.Lp]
  refine div_le_div_of_nonneg_right (bound.trans ?_) g.Lp.le
  rw [add_mul]
  exact add_le_add_left (le_mul_of_one_le_right hc.le g.ell) _

lemma result (G : Goldbach.GRH) (t : ℝ) (ht : 0 < t) :
    ∃ B : ℝ, 0 < B ∧ ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      0 < (P X).card ∧ |target X ⌊t*L X⌋₊| ≤ B*Real.log (2*L X)/L X := by
  obtain ⟨A,hA⟩ := proper_ex
  obtain ⟨K,hk,hK⟩ := prog_ex G hA
  obtain ⟨x,hx⟩ := eventually_atTop.1 (reg ht)
  have h1 := hA.1
  have h2 : 0 < K := by linarith
  refine ⟨cost A K t + 8,by unfold cost; positivity,max 3 x,le_max_left _ _,?_⟩
  intro X hX
  have g := hx X ((le_max_right _ _).trans hX)
  exact ⟨by have h := g.npos; unfold n at h; exact_mod_cast h, main g hA hk hK⟩

end
end LargeDiv

theorem Conjectures.TriangleLogSaving.By18 : (open scoped Classical in
let primes := fun X : ℕ => (Finset.Ioc X (2*X)).filter Nat.Prime
let gaps := fun X H q : ℕ => (Finset.Icc 1 H).filter fun h => X+h < q
let C := fun X H : ℕ => ∑ q ∈ primes X, ((gaps X H q).filter fun h => Nat.Prime (q-h)).card
∀ t : ℝ, 0 < t → ∃ B : ℝ, 0 < B ∧ ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
let L := Real.log X
let H := ⌊t*L⌋₊
let n := (primes X).card
let M := (Finset.Icc 2 X).filter fun r => Nat.Prime r ∧ X < r^3
let d := fun r : ℕ => (((primes X).filter fun q =>
  ∃ h ∈ gaps X H q, H < r ∧ r ∣ (q-h)).card:ℝ)/n
let V := (∑ r ∈ M, Real.log r * d r)/L
let ref := (H:ℝ)/(X*L) * ∑ r ∈ M, Real.log r * (((2*X/r - X/r:ℕ)):ℝ)
0 < n ∧ |V - ref + ((C X H:ℝ)/n - (H:ℝ)/L)| ≤ B*Real.log (2*L)/L) := by
  exact LargeDiv.result LFunction_eq_zero_re
