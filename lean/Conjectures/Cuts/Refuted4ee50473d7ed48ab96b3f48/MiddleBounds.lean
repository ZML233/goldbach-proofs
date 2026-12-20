import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.MiddleLoss
import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.MiddleMass

namespace Drift.Middle
open Finset GN06.Translate.Bounded
open scoped Classical
noncomputable section

variable {t a N W s : ℕ} {Q : Finset ℕ}

theorem inverse_tail (ha : 0 < a) (N : ℕ) :
    (∑ q ∈ Ioc a N, ((q:ℝ)⁻¹)^2) ≤ (a:ℝ)⁻¹ := by
  by_cases h : a ≤ N
  · suffices (∑ q ∈ Ioc a N, ((q:ℝ)⁻¹)^2) ≤ (a:ℝ)⁻¹ - (N:ℝ)⁻¹ from
      this.trans (sub_le_self _ (by positivity))
    induction N, h using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [sum_Ioc_succ_top hn, Nat.cast_succ]
      apply (add_le_add ih le_rfl).trans
      have hx : (0:ℝ) < n := by exact_mod_cast ha.trans_le hn
      have hy : (((n:ℝ)+1)⁻¹)^2 ≤ (n:ℝ)⁻¹ - ((n:ℝ)+1)⁻¹ := by
        field_simp
        linarith
      linarith
  rw [Ioc_eq_empty_of_le (le_of_not_ge h),sum_empty]
  positivity

def primes (t : ℕ) : Finset ℕ :=
  (Ioc (t^100) (2^(t^2)*t^10)).filter Nat.Prime

theorem mem_primes {q : ℕ} : q ∈ primes t ↔ q.Prime ∧ t^100 < q ∧ q ≤ 2^(t^2)*t^10 := by
  rw [primes,mem_filter,mem_Ioc,and_comm]

theorem ten_power (ht : 105 ≤ t) : t^10 ≤ 2^(t^2) :=
  calc
    _ ≤ (2^t)^10 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ ≤ 2^(t^2) := by
      rw [← pow_mul,sq]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

theorem prime_large (ht : 105 ≤ t) {q : ℕ} (hq : q ∈ primes t) : 105 ≤ q := by
  have h := (mem_primes.mp hq).2.1
  have hh : t^1 ≤ t^100 := Nat.pow_le_pow_right (by omega) (by decide)
  rw [pow_one] at hh
  omega

theorem uniform_product (ht : 105 ≤ t) :
    1 ≤ (∏ q ∈ primes t, (1 - 7/(q:ℝ))) * (t:ℝ)^30 := by
  have hh (q : ℕ) (hq : q ∈ primes t) :
      q.Prime ∧ 105 ≤ q ∧ q ≤ 2^(t^2+t^2) := by
    refine ⟨(mem_primes.mp hq).1,prime_large ht hq,?_⟩
    rw [pow_add]
    exact (mem_primes.mp hq).2.2.trans (Nat.mul_le_mul_left _ (ten_power ht))
  have hn (q : ℕ) (h : q ∈ primes t) : 0 ≤ 1 - 7/(q:ℝ) := by
    have hx : (105:ℝ) ≤ q := by exact_mod_cast prime_large ht h
    exact sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0 < (q:ℝ))).mpr (by linarith))
  apply (sieve_product hh).trans
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg hn)
  rw [show 30 = 3*10 by decide, pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  have h : (105:ℝ) ≤ t := by exact_mod_cast ht
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (t:ℝ))]

theorem from_floor (ht : 105 ≤ t) (hs : 2^(t^2) / t^6 ≤ s) :
    2^(t^2) ≤ 2 * s * t^6 := by
  have ht' : 0 < t := by omega
  have h6 : t^6 ≤ 2^(t^2) := (Nat.pow_le_pow_right ht' (by decide : 6 ≤ 10)).trans (ten_power ht)
  have h1 := Nat.div_pos h6 (pow_pos ht' _)
  apply (Nat.lt_mul_div_succ (2^(t^2)) (pow_pos ht' 6)).le.trans
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (by omega)

def aim (t : ℕ) : ℝ := (2:ℝ)^(t^2) / (t:ℝ)^37

theorem mean_enough (ht : 105 ≤ t) (hs : 2^(t^2) / t^6 ≤ s) :
    2 * aim t ≤ (s:ℝ) * ∏ q ∈ primes t, (1 - 7/(q:ℝ)) := by
  have h : (105:ℝ) ≤ t := by exact_mod_cast ht
  have ht' : (0:ℝ) < t := by linarith
  apply le_of_mul_le_mul_right _ (pow_pos ht' 30)
  rw [mul_assoc (s:ℝ)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (uniform_product ht) (Nat.cast_nonneg s))
  rw [mul_one,aim]
  have hw : (2:ℝ)^(t^2) ≤ 2 * (s:ℝ) * (t:ℝ)^6 := by exact_mod_cast from_floor ht hs
  field_simp
  linarith only [hw,mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ t by linarith)
    (by positivity : 0 ≤ (s:ℝ) * (t:ℝ)^6)]

def impact (t q : ℕ) : ℝ := (76 * (2:ℝ)^(t^2) * (t:ℝ)^10) * (q:ℝ)⁻¹

theorem impact_enough (ht : 105 ≤ t) {q : ℕ} (hq : q ∈ primes t) :
    ((38 * (2^(t^2)/q + 1) : ℕ) : ℝ) ≤ impact t q := by
  have hx : (105:ℝ) ≤ q := by exact_mod_cast prime_large ht hq
  have hq' : (0:ℝ) < q := by linarith
  have ht' : (1:ℝ) ≤ (t:ℝ)^10 :=
    one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ t))
  have hh : (q:ℝ) ≤ (2:ℝ)^(t^2) * (t:ℝ)^10 := by exact_mod_cast (mem_primes.mp hq).2.2
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  apply (mul_le_mul_of_nonneg_left (add_le_add Nat.cast_div_le le_rfl) (Nat.cast_nonneg 38)).trans
  rw [impact]
  push_cast
  field_simp
  linarith [mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ (2:ℝ)^(t^2))]

theorem variance_enough (ht : 105 ≤ t) :
    2 * ((1+(t^2 + t^2) : ℕ):ℝ) * (∑ q ∈ primes t, impact t q ^ 2) ≤ (aim t)^2 := by
  have h : (105:ℝ) ≤ t := by exact_mod_cast ht
  have ht' : (0:ℝ) < t := by linarith
  have ht'' : 0 < t := by omega
  have hu : (∑ q ∈ primes t, ((q:ℝ)⁻¹)^2) ≤ ((t:ℝ)^100)⁻¹ := by
    rw [← Nat.cast_pow]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)).trans (inverse_tail (pow_pos ht'' 100) _)
  simp only [impact, mul_pow, ← mul_sum]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by positivity))
    (by positivity)).trans
  rw [aim]
  push_cast
  have h₂ : 1 + ((t:ℝ)^2 + (t:ℝ)^2) ≤ 3*(t:ℝ)^2 := by nlinarith only [h, sq_nonneg ((t:ℝ)-1)]
  have h₄ : (34656:ℝ) ≤ (t:ℝ)^4 :=
    (show (34656:ℝ) ≤ 105^4 by norm_num).trans (pow_le_pow_left₀ (by norm_num) h 4)
  field_simp
  linarith only [h₂,mul_le_mul_of_nonneg_right h₄ (sq_nonneg (t:ℝ))]

end
end Drift.Middle
