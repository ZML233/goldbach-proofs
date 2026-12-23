import Conjectures.TriangleLogSaving.Je01

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
open Finset Filter Topology

/- The rate of the chain and the growth estimates of Je09 for this rate. -/
def num : ℤ := 32498629873883033893883576359
def den : ℤ := 402949130870767480497810819293
def modulus : ℤ := 4176838373
noncomputable def rate : ℝ := (num : ℝ) / den
def rateQ : ℚ := (num : ℚ) / den

lemma den_ne : (den : ℝ) ≠ 0 := by norm_num [den]
lemma rate_ne : rate ≠ 0 := div_ne_zero (by norm_num [num]) den_ne
lemma rate_lt : |rate| < 1 := by norm_num [rate,num,den]
lemma rate_cast : (rateQ : ℝ) = rate := by simp [rateQ,rate]

lemma rate_coprime : IsCoprime num den :=
  ⟨214972950985233275091054292053,
   -17337985943456785626626301082,by decide +kernel⟩

lemma modulus_coprime : IsCoprime modulus den :=
  ⟨88361185165500271361115651667,
   -915923030,by decide +kernel⟩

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

/- After clearing powers of the denominator, the numerator divides every
term except possibly the constant term. -/
lemma constant_bound {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    {p q r s : ℤ}
    (h : (p : ℝ) * rate ^ i + q * rate ^ j + r + s * rate ^ k = 0) (hr : r ≠ 0) :
    i ≤ r.natAbs := by
  have he := congrArg (fun z : ℝ => z * (den : ℝ) ^ k) h
  rw [add_mul,add_mul,add_mul,mul_assoc,rate_clear (hij.trans hjk),mul_assoc,
    rate_clear hjk,mul_assoc,rate_clear le_rfl,zero_mul] at he
  have hz : p * (num ^ i * den ^ (k-i)) + q * (num ^ j * den ^ (k-j)) +
      r * den ^ k + s * (num ^ k * den ^ (k-k)) = 0 := by exact_mod_cast he
  have hh (m : ℕ) (hm : i ≤ m) (z : ℤ) :
      num ^ i ∣ z * (num ^ m * den ^ (k-m)) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow num hm) _) _
  have hd : num ^ i ∣ r * den ^ k := by
    rw [show r * den ^ k =
      - (p * (num ^ i * den ^ (k-i)) + q * (num ^ j * den ^ (k-j)) +
      s * (num ^ k * den ^ (k-k))) by linear_combination hz]
    exact dvd_neg.mpr (dvd_add (dvd_add (hh _ le_rfl _) (hh _ hij _))
      (hh _ (hij.trans hjk) _))
  have ha := Int.natAbs_le_of_dvd_ne_zero (rate_coprime.pow.dvd_of_dvd_mul_right hd) hr
  rw [Int.natAbs_pow] at ha
  exact Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left (by decide : 2 ≤ num.natAbs) i).trans ha)

/- For a fixed pair of leading coefficients, all nonzero normalized
leading terms are bounded away from zero. -/
lemma lead_lower (a b : ℝ) (ha : a ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, a + b * rate ^ n ≠ 0 → c ≤ |a + b * rate ^ n| := by
  have ht : Tendsto (fun n : ℕ => |a + b * rate ^ n|) atTop (𝓝 |a|) := by
    have hp : Tendsto (fun n : ℕ => rate ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one rate_lt
    simpa using (tendsto_const_nhds (x := a) |>.add (hp.const_mul b)).abs
  have hp : 0 < |a| := abs_pos.mpr ha
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (lt_mem_nhds (half_lt_self hp)))
  have aux (M : ℕ) : ∃ c : ℝ, 0 < c ∧ c ≤ |a| / 2 ∧
      ∀ n < M, a + b * rate ^ n ≠ 0 → c ≤ |a + b * rate ^ n| := by
    induction M with
    | zero => exact ⟨_,half_pos hp,le_rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ m ih =>
      obtain ⟨c,hc,hle,h⟩ := ih
      by_cases e : a + b * rate ^ m = 0
      · refine ⟨c,hc,hle,fun n hn hne => h n ?_ hne⟩
        exact lt_of_le_of_ne (Nat.le_of_lt_succ hn) (by rintro rfl; exact hne e)
      · refine ⟨min c |a + b * rate ^ m|,lt_min hc (abs_pos.mpr e),
            (min_le_left _ _).trans hle,?_⟩
        intro n hn hne
        rcases (Nat.le_of_lt_succ hn).eq_or_lt with rfl|hn'
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (h n hn' hne)
  obtain ⟨c,hc,hle,h⟩ := aux N
  refine ⟨c,hc,fun n hn => ?_⟩
  rcases lt_or_ge n N with hl|hl
  · exact h n hl hn
  · exact hle.trans (hN n hl).le

lemma growth_ordered (a b p q r s : ℤ) :
    ∀ᶠ k : ℕ in atTop, ∀ i j : ℕ, i ≤ j → j ≤ k → a ≠ 0 →
      (a : ℝ) * rate ^ i + b * rate ^ j ≠ 0 →
      (k : ℝ) * (a * rate ^ i + b * rate ^ j) +
        p * rate ^ i + q * rate ^ j + r + s * rate ^ k ≠ 0 := by
  by_cases ha : a = 0
  · exact Eventually.of_forall fun _ _ _ _ _ h => (h ha).elim
  obtain ⟨c,hc,hl⟩ := lead_lower a b (by exact_mod_cast ha)
  let R := |(r : ℝ)| / |rate| ^ r.natAbs
  let M := |(p : ℝ)| + |(q : ℝ)| + R + |(s : ℝ)|
  obtain ⟨N,hN⟩ := exists_nat_gt (M / c)
  filter_upwards [eventually_ge_atTop N] with k hk
  intro i j hij hjk _ hn he
  have hp : 0 < |rate| := abs_pos.mpr rate_ne
  have hb (n : ℕ) (h : i ≤ n) (z : ℤ) :
      |(z : ℝ) * rate ^ n| ≤ |(z : ℝ)| * |rate| ^ i := by
    rw [abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le rate_lt.le h) (abs_nonneg _)
  have hr : |(r : ℝ)| ≤ R * |rate| ^ i := by
    by_cases hz : r = 0
    · simp [R,hz]
    have bound : i ≤ r.natAbs := by
      apply constant_bound hij hjk (p := (k:ℤ)*a+p) (q := (k:ℤ)*b+q) (s := s) _ hz
      push_cast
      linear_combination he
    calc
      _ = R * |rate| ^ r.natAbs := (div_mul_cancel₀ _ (pow_pos hp _).ne').symm
      _ ≤ R * |rate| ^ i := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hp.le rate_lt.le bound) (by unfold R; positivity)
  have lead : c * |rate| ^ i ≤ |(a : ℝ) * rate ^ i + b * rate ^ j| := by
    have eh : (a : ℝ) * rate ^ i + b * rate ^ j =
        (a + b * rate ^ (j-i)) * rate ^ i := by
      rw [add_mul,mul_assoc,← pow_add,Nat.sub_add_cancel hij]
    rw [eh] at hn ⊢
    rw [abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_right (hl _ (left_ne_zero_of_mul hn)) (pow_pos hp i).le
  have upper : |(p : ℝ) * rate ^ i + q * rate ^ j + r + s * rate ^ k| ≤ M * |rate| ^ i := by
    simp only [M,add_mul]
    exact (abs_add_le ..).trans (add_le_add
      ((abs_add_le ..).trans (add_le_add
        ((abs_add_le ..).trans (add_le_add (hb _ le_rfl p) (hb _ hij q))) hr))
      (hb _ (hij.trans hjk) s))
  have lower : M * |rate| ^ i < |(k : ℝ) * (a * rate ^ i + b * rate ^ j)| := by
    rw [abs_mul,Nat.abs_cast]
    have hM : M < (k : ℝ) * c := (div_lt_iff₀ hc).mp
      (hN.trans_le (by exact_mod_cast hk))
    exact (mul_lt_mul_of_pos_right hM (pow_pos hp i)).trans_le
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left lead (by positivity))
  rw [show (k : ℝ) * (a * rate ^ i + b * rate ^ j) =
      -(p * rate ^ i + q * rate ^ j + r + s * rate ^ k) by linear_combination he,abs_neg] at lower
  exact lower.not_ge upper

lemma growth (a b p q r s : ℤ) :
    ∀ᶠ k : ℕ in atTop, ∀ i j : ℕ, i ≤ k → j ≤ k → a ≠ 0 → (j < i → b ≠ 0) →
      (a : ℝ) * rate ^ i + b * rate ^ j ≠ 0 →
      (k : ℝ) * (a * rate ^ i + b * rate ^ j) +
        p * rate ^ i + q * rate ^ j + r + s * rate ^ k ≠ 0 := by
  filter_upwards [growth_ordered a b p q r s,growth_ordered b a q p r s] with k h h'
  intro i j hi hj ha hb hn he
  rcases le_or_gt i j with hij|hij
  · exact h i j hij hj ha hn he
  · apply h' j i hij.le hi (hb hij) (by rw [add_comm]; exact hn)
    linear_combination he

lemma growthQ (a b p q : ℤ) (r s : ℚ) :
    ∀ᶠ k : ℕ in atTop, ∀ i j : ℕ, i ≤ k → j ≤ k → a ≠ 0 → (j < i → b ≠ 0) →
      (a : ℝ) * rate ^ i + b * rate ^ j ≠ 0 →
      (k : ℝ) * (a * rate ^ i + b * rate ^ j) +
        p * rate ^ i + q * rate ^ j + r + s * rate ^ k ≠ 0 := by
  let c : ℤ := ↑r.den * ↑s.den
  have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast r.den_nz) (by exact_mod_cast s.den_nz)
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have hr : (c : ℝ) * r = ↑r.num * (s.den : ℝ) := by
    have he : (r : ℝ) * r.den = r.num := by
      exact_mod_cast Rat.mul_den_eq_num r
    unfold c
    push_cast
    rw [← he]
    ring
  have hs : (c : ℝ) * s = ↑s.num * (r.den : ℝ) := by
    have he : (s : ℝ) * s.den = s.num := by
      exact_mod_cast Rat.mul_den_eq_num s
    unfold c
    push_cast
    rw [← he]
    ring
  filter_upwards [growth (c*a) (c*b) (c*p) (c*q) (r.num*s.den) (s.num*r.den)] with k hk
  intro i j hi hj ha hb hn he
  apply hk i j hi hj (mul_ne_zero hc ha) (fun h => mul_ne_zero hc (hb h))
  · push_cast
    rw [mul_assoc,mul_assoc (c : ℝ) (b : ℝ),← mul_add]
    exact mul_ne_zero hc' hn
  · push_cast
    rw [← hr,← hs]
    linear_combination (c : ℝ) * he

end TLS09.J15
