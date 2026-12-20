import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxBase
noncomputable section
open Finset Filter
open scoped Classical
namespace Mx

private lemma exponent_bound {p k : ℕ} (hp : 2 ≤ p) (hk : 0 < k) (m : ℕ) :
    (m+1)^k ≤ (if p < 2^k then k^k else 1) * p^m := by
  split
  · have hm : m+1 ≤ k * (m/k + 1) := by
      rw [mul_add, mul_one]
      have := Nat.mod_add_div m k
      have := Nat.mod_lt m hk
      omega
    calc
      (m+1)^k ≤ (k * 2^(m/k))^k :=
        Nat.pow_le_pow_left (hm.trans (Nat.mul_le_mul_left k (Nat.succ_le_of_lt Nat.lt_two_pow_self))) _
      _ = k^k * 2^(m/k*k) := by rw [mul_pow, pow_mul]
      _ ≤ k^k * p^m := by
        apply Nat.mul_le_mul_left
        exact (Nat.pow_le_pow_left hp _).trans
          (Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self m k))
  · rename_i h
    rw [one_mul]
    calc
      (m+1)^k ≤ (2^m)^k := Nat.pow_le_pow_left (Nat.succ_le_of_lt Nat.lt_two_pow_self) _
      _ = (2^k)^m := by rw [← pow_mul, Nat.mul_comm m k, pow_mul]
      _ ≤ p^m := Nat.pow_le_pow_left (le_of_not_gt h) _

private lemma divisor_bound {k : ℕ} (hk : 0 < k) :
    ∃ C : ℕ, ∀ a : ℕ, 0 < a → a.divisors.card ^ k ≤ C * a := by
  refine ⟨(k^k)^(2^k), ?_⟩
  intro a ha
  have hc : (∏ p ∈ a.primeFactors, if p < 2^k then k^k else 1) ≤ (k^k)^(2^k) := by
    rw [← prod_filter, prod_const]
    apply Nat.pow_le_pow_right (by positivity)
    have hs : a.primeFactors.filter (fun p => p < 2^k) ⊆ range (2^k) :=
      fun _ hp => mem_range.mpr (mem_filter.mp hp).2
    exact (card_le_card hs).trans_eq (card_range _)
  rw [Nat.card_divisors ha.ne', ← prod_pow]
  calc
    _ ≤ ∏ p ∈ a.primeFactors, (if p < 2^k then k^k else 1) * p^(a.factorization p) := by
      exact prod_le_prod (fun p hp => exponent_bound (Nat.prime_of_mem_primeFactors hp).two_le hk _)
    _ ≤ (k^k)^(2^k) * a := by
      rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization ha.ne']
      exact Nat.mul_le_mul_right _ hc

private lemma cost_bound (n a : ℕ) (ha : 0 < a) :
    |cost n a| ≤ (a.divisors.card : ℝ) := by
  let s := (Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n)
  have hs : s ⊆ a.divisors := fun _ hd =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2.1, ha.ne'⟩
  rw [cost, abs_neg]
  calc
    _ ≤ ∑ d ∈ s, |(ArithmeticFunction.moebius d : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ s, (1 : ℝ) := by
      refine sum_le_sum fun d _ => ?_
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    _ = (s.card : ℝ) := by simp
    _ ≤ (a.divisors.card : ℝ) := by exact_mod_cast card_le_card hs

private lemma scale_upper {Y u a : ℕ} (hy : 4 ≤ Y) (hu : u ≤ Y^1599)
    (ha : a ≤ 4*u) : a ≤ Y^1600 := by
  calc
    a ≤ Y^1599 * Y := ha.trans ((Nat.mul_le_mul hy hu).trans_eq (Nat.mul_comm _ _))
    _ = Y^1600 := by rw [← pow_succ]

private lemma cost_eventually :
    ∀ᶠ Y : ℕ in atTop, ∀ n a : ℕ, 0 < a → a ≤ Y^1600 → |cost n a| ≤ (Y : ℝ) := by
  obtain ⟨C, hc⟩ := divisor_bound (k := 2000) (by decide)
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop 1] with Y hC hy
  intro n a ha htop
  have hd : a.divisors.card ≤ Y := by
    apply (Nat.pow_le_pow_iff_left (n := 2000) (by decide)).mp
    calc
      _ ≤ C * a := hc a ha
      _ ≤ Y * Y^1600 := Nat.mul_le_mul hC htop
      _ = Y^1601 := by rw [← pow_succ']
      _ ≤ Y^2000 := pow_le_pow_right₀ hy (by decide)
  exact (cost_bound n a ha).trans (by exact_mod_cast hd)

theorem wBound : ∀ᶠ Y : ℕ in atTop, ∀ A B P Q, Scale Y A B P Q → ∀ e ∈ edges A B P Q, |w e| ≤ (Y:ℝ)^3/2 := by
  filter_upwards [cost_eventually] with Y hc
  intro A B P Q h e he
  have hy : 4 ≤ Y := le_trans (by decide) h.big
  have ha : e.1.1 ∈ Ioc A (4*A) :=
    (mem_product.mp (mem_product.mp (mem_filter.mp he).1).1).1
  have hb : e.1.2 ∈ Ioc B (4*B) :=
    (mem_filter.mp (mem_product.mp (mem_product.mp (mem_filter.mp he).1).1).2).1
  have hA : A ≤ Y^1599 := h.ah.trans (pow_le_pow_right₀ (show 1 ≤ Y by omega) (by decide))
  obtain ⟨ha₁, ha₂⟩ := mem_Ioc.mp ha
  obtain ⟨hb₁, hb₂⟩ := mem_Ioc.mp hb
  rw [w, abs_mul]
  calc
    _ ≤ (Y:ℝ) * Y := mul_le_mul
      (hc _ _ (Nat.zero_lt_of_lt ha₁) (scale_upper hy hA ha₂))
      (hc _ _ (Nat.zero_lt_of_lt hb₁) (scale_upper hy h.bh hb₂))
      (abs_nonneg _) (by positivity)
    _ ≤ (Y:ℝ)^3/2 := by
      have hy' : (2 : ℝ) ≤ Y := by exact_mod_cast (show 2 ≤ Y by omega)
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), pow_succ, pow_two]
      exact mul_le_mul_of_nonneg_left hy' (by positivity)

private lemma prime_lower {Y d : ℕ} (hd : d ∈ primesD Y) : Y^300 ≤ 3*d := by
  have h := (mem_Ioc.mp (mem_filter.mp hd).1).1
  have hl := (Nat.div_lt_iff_lt_mul (by decide : 0 < 20)).mp h
  omega

private lemma prime_count {Y a : ℕ} (hy : 4 ≤ Y) (ha : 0 < a) (htop : a ≤ Y^1600) :
    ((primesD Y).filter (fun d => d ∣ a)).card ≤ 6 := by
  let s := (primesD Y).filter (fun d => d ∣ a)
  have hs : s ⊆ a.primeFactors := by
    intro d hd
    obtain ⟨hdY, hda⟩ := mem_filter.mp hd
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hdY).2, hda, ha.ne'⟩
  have hprod : (∏ d ∈ s, d) ∣ a :=
    (prod_dvd_prod_of_subset s a.primeFactors (fun d => d) hs).trans
      (Nat.prod_primeFactors_dvd a)
  have hmin : ∀ d ∈ s, Y^299 ≤ d := by
    intro d hd
    have h := prime_lower (mem_filter.mp hd).1
    have hu : Y^299 * 3 ≤ 3*d := calc
      _ ≤ Y^299 * Y := Nat.mul_le_mul_left _ (by omega)
      _ = Y^300 := by rw [← pow_succ]
      _ ≤ 3*d := h
    omega
  change s.card ≤ 6
  by_contra! hcard
  have hy0 : 0 < Y := by omega
  have hlt : Y^1600 < Y^1600 := calc
    _ < Y^(299*7) := pow_lt_pow_right₀ (show 1 < Y by omega) (by decide)
    _ = (Y^299)^7 := pow_mul _ _ _
    _ ≤ (Y^299)^s.card := Nat.pow_le_pow_right (by positivity) hcard
    _ ≤ ∏ d ∈ s, d := pow_card_le_prod s (fun d => d) _ hmin
    _ ≤ a := Nat.le_of_dvd ha hprod
    _ ≤ Y^1600 := htop
  exact (lt_irrefl _) hlt

private lemma reciprocal_bound {Y : ℕ} (hy : 0 < Y) :
    (∑ d ∈ primesD Y, 1 / (d:ℝ)) ≤ 3 := by
  have hcard : (primesD Y).card ≤ Y^300 := by
    unfold primesD
    apply (card_filter_le _ _).trans
    rw [Nat.card_Ioc]
    exact Nat.sub_le _ _
  have hpos : 0 < (↑(Y^300 : ℕ) : ℝ) := by positivity
  calc
    _ ≤ ∑ _d ∈ primesD Y, (3 : ℝ) / ↑(Y^300 : ℕ) := by
      refine sum_le_sum fun d hd => ?_
      have hdpos : 0 < (d:ℝ) := by exact_mod_cast (mem_filter.mp hd).2.pos
      rw [div_le_div_iff₀ hdpos hpos, one_mul]
      exact_mod_cast prime_lower hd
    _ = ((primesD Y).card : ℝ) * (3 / ↑(Y^300 : ℕ)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ↑(Y^300 : ℕ) * (3 / (↑(Y^300 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = 3 := by rw [mul_div_cancel₀ _ hpos.ne']

theorem xBound {Y A B P Q : ℕ} (h : Scale Y A B P Q) : ∀ e ∈ box A B P Q, |weight Y e| ≤ 10 := by
  intro e he
  have hy : 4 ≤ Y := le_trans (by decide) h.big
  have hy0 : 0 < Y := by omega
  have ha : e.1.1 ∈ Ioc A (4*A) := (mem_product.mp (mem_product.mp he).1).1
  obtain ⟨ha₁, ha₂⟩ := mem_Ioc.mp ha
  have hA : A ≤ Y^1599 := h.ah.trans (pow_le_pow_right₀ hy0 (by decide))
  have hc : (((primesD Y).filter (fun d => d ∣ e.1.1)).card : ℝ) ≤ 6 := by
    exact_mod_cast prime_count hy (Nat.zero_lt_of_lt ha₁) (scale_upper hy hA ha₂)
  have hs : 0 ≤ ∑ d ∈ primesD Y, 1 / (d:ℝ) := sum_nonneg fun _ _ => by positivity
  unfold weight x atom
  rw [sum_sub_distrib, sum_boole]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hs]
  exact (add_le_add hc (reciprocal_bound hy0)).trans (by norm_num)

end Mx
