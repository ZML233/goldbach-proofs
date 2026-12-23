import Mathlib

/- SPDX-License-Identifier: Apache-2.0 -/

namespace TLS14
open Finset

open Filter

def num : ℤ := -1067988494906297249602049948025646839174635133
def den : ℤ := 4788965961713097001539305653168652688084157970
def modulus : ℤ := 124358513
noncomputable def rate : ℝ := (num : ℝ) / den
def rateQ : ℚ := (num : ℚ) / den

lemma den_ne : (den : ℝ) ≠ 0 := by norm_num [den]
lemma rate_ne : rate ≠ 0 := div_ne_zero (by norm_num [num]) den_ne
lemma rate_lt : |rate| < 1 := by norm_num [rate,num,den]
lemma rate_cast : (rateQ : ℝ) = rate := by simp [rateQ,rate]

lemma rate_coprime : IsCoprime num den :=
  ⟨3882672344936756544042659943634386330488515183,
   865875729131301091720100130375293920664811722,by decide +kernel⟩

lemma modulus_coprime : IsCoprime modulus den :=
  ⟨4224207535766447721438845887735695277242382517,
   -109693026,by decide +kernel⟩

lemma divides_num : modulus ∣ num := by decide +kernel

lemma rate_clear {i k : ℕ} (hi : i ≤ k) :
    rate ^ i * (den : ℝ) ^ k = ↑(num ^ i * den ^ (k-i) : ℤ) := by
  rw [rate,div_pow,Int.cast_mul,Int.cast_pow,Int.cast_pow]
  conv_lhs => rhs; rw [← Nat.add_sub_of_le hi,pow_add]
  rw [← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ den_ne)]

lemma lead_mod {x y : ℤ} {i j : ℕ} (hij : i < j) (hx : ¬ modulus ∣ x) :
    (x : ℝ) * rate ^ i + y * rate ^ j ≠ 0 := by
  intro h
  have he := congrArg (fun z : ℝ => z * (den : ℝ) ^ j) h
  rw [add_mul,mul_assoc,rate_clear hij.le,mul_assoc,rate_clear le_rfl,zero_mul,
    Nat.sub_self,pow_zero,mul_one] at he
  have hi : x * (num ^ i * den ^ (j - i)) + y * num ^ j = 0 := by exact_mod_cast he
  have hn : num ^ i ≠ 0 := pow_ne_zero _ (by decide +kernel)
  have heq : x * den ^ (j-i) = -y * num ^ (j-i) := by
    apply mul_left_cancel₀ hn
    have hp : num ^ j = num ^ i * num ^ (j-i) := by
      rw [← pow_add,Nat.add_sub_of_le hij.le]
    rw [hp] at hi
    linear_combination hi
  apply hx
  apply (modulus_coprime.pow_right (n := j-i)).dvd_of_dvd_mul_right
  rw [heq]
  exact dvd_mul_of_dvd_right (divides_num.trans (dvd_pow_self _ (by omega))) _

lemma rate_inj : Function.Injective (fun i : ℕ => rate ^ i) := by
  intro i j h
  have hp : |rate| ^ i = |rate| ^ j := by simpa [abs_pow] using congrArg abs h
  exact (pow_right_strictAnti₀ (abs_pos.mpr rate_ne) rate_lt).injective hp

end TLS14
