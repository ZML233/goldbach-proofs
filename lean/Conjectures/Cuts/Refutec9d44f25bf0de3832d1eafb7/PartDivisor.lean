import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxWalk
noncomputable section
open Finset Filter
open scoped Classical
namespace Mx

private theorem primePowerBound {p m : ℕ} (hp : 2 ≤ p) (hm : 0 < m) (k : ℕ) :
    (k + 1)^m ≤ (if p < 2^m then m^m else 1) * p^k := by
  split
  · calc
      (k + 1)^m ≤ (m * 2^(k / m))^m := by
        apply Nat.pow_le_pow_left
        exact (Nat.succ_le_of_lt (Nat.lt_mul_div_succ k hm)).trans
          (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt Nat.lt_two_pow_self))
      _ = m^m * 2^(k / m * m) := by rw [mul_pow, pow_mul]
      _ ≤ m^m * p^k := Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_mul_le_self k m)).trans
          (Nat.pow_le_pow_left hp k))
  · rename_i h
    rw [one_mul]
    calc
      (k + 1)^m ≤ (2^k)^m := Nat.pow_le_pow_left Nat.lt_two_pow_self m
      _ = (2^m)^k := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ p^k := Nat.pow_le_pow_left (le_of_not_gt h) k

private theorem divisorPowerBound {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    n.divisors.card ^ m ≤ (m^m)^(2^m) * n := by
  have hc : (n.primeFactors.filter fun p => p < 2^m).card ≤ 2^m := by
    have hs : (n.primeFactors.filter fun p => p < 2^m) ⊆ range (2^m) :=
      fun _ hp => mem_range.mpr (mem_filter.mp hp).2
    exact (card_le_card hs).trans (card_range _).le
  rw [Nat.card_divisors hn.ne', ← prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < 2^m then m^m else 1) * p^(n.factorization p) :=
      prod_le_prod fun p hp => primePowerBound (Nat.prime_of_mem_primeFactors hp).two_le hm _
    _ = (m^m)^((n.primeFactors.filter fun p => p < 2^m).card) * n := by
      rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn.ne',
        ← prod_filter (fun p => p < 2^m) (fun _ => m^m), prod_const]
    _ ≤ _ := Nat.mul_le_mul_right n (Nat.pow_le_pow_right (pow_pos hm _) hc)

private theorem divisorLimitAt (k : ℕ) :
    ∀ᶠ Y : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ Y^k → n.divisors.card ≤ Y := by
  filter_upwards [eventually_ge_atTop (((k + 1)^(k + 1))^(2^(k + 1)))] with Y hY
  intro n hn h
  apply (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero k)).mp
  calc
    n.divisors.card ^ (k + 1) ≤ ((k + 1)^(k + 1))^(2^(k + 1)) * n :=
      divisorPowerBound hn (Nat.succ_pos k)
    _ ≤ Y * Y^k := Nat.mul_le_mul hY h
    _ = Y^(k + 1) := (pow_succ' Y k).symm

theorem divisorLimit : ∀ᶠ Y : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ Y^5000 → n.divisors.card ≤ Y := by
  exact divisorLimitAt 5000

private theorem modEqOfDvdDist {d h f : ℕ} (hd : d ∣ Nat.dist h f) :
    f ≡ h [MOD d] := by
  rcases le_total h f with hf | hf
  · rw [Nat.dist_eq_sub_of_le hf] at hd
    exact ((Nat.modEq_iff_dvd' hf).mpr hd).symm
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hf] at hd
    exact (Nat.modEq_iff_dvd' hf).mpr hd

private theorem countDist {S : Finset ℕ} {M : ℕ} (hS : ∀ x ∈ S, x ≤ M) (d h : ℕ) :
    (S.filter fun x => d ∣ Nat.dist h x).card ≤ M / d + 1 := by
  have count : (S.filter fun x => d ∣ Nat.dist h x).card ≤ (range (M / d + 1)).card := by
    apply card_le_card_of_injOn (fun x => x / d)
    · intro x hx
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hS x (mem_filter.mp hx).1)))
    · intro x hx y hy hxy
      have rx : x % d = h % d := modEqOfDvdDist (mem_filter.mp hx).2
      have ry : y % d = h % d := modEqOfDvdDist (mem_filter.mp hy).2
      change x / d = y / d at hxy
      calc
        x = x % d + d * (x / d) := (Nat.mod_add_div x d).symm
        _ = y % d + d * (y / d) := by rw [rx, ry, hxy]
        _ = y := Nat.mod_add_div y d
  exact count.trans (card_range _).le

private theorem gcdSum {S : Finset ℕ} {M e : ℕ} (hS : ∀ x ∈ S, x ≤ M)
    (he : 0 < e) (h : ℕ) :
    (∑ x ∈ S, (Nat.dist h x).gcd e) ≤ e.divisors.card * (M + e) := by
  calc
    _ ≤ ∑ x ∈ S, ∑ d ∈ e.divisors, if d ∣ Nat.dist h x then d else 0 := by
      refine sum_le_sum fun x _ => ?_
      have hg : (Nat.dist h x).gcd e ∈ e.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, he.ne'⟩
      have hb := single_le_sum (f := fun d => if d ∣ Nat.dist h x then d else 0)
        (fun _ _ => Nat.zero_le _) hg
      rwa [ite_eq_left (Nat.gcd_dvd_left _ _)] at hb
    _ = ∑ d ∈ e.divisors, ∑ x ∈ S, if d ∣ Nat.dist h x then d else 0 := sum_comm
    _ ≤ ∑ _d ∈ e.divisors, (M + e) := by
      refine sum_le_sum fun d hd => ?_
      rw [← sum_filter (fun x => d ∣ Nat.dist h x) (fun _ => d), sum_const, smul_eq_mul]
      calc
        _ ≤ (M / d + 1) * d := Nat.mul_le_mul_right d (countDist hS d h)
        _ = M / d * d + d := by rw [add_mul, one_mul]
        _ ≤ M + e := Nat.add_le_add (Nat.div_mul_le_self _ _)
          (Nat.le_of_dvd he (Nat.dvd_of_mem_divisors hd))
    _ = _ := by rw [sum_const, smul_eq_mul]

private theorem sumPow {S : Finset ℕ} {Y : ℕ} (k : ℕ) (hS : S.card ≤ Y^1600)
    {g : ℕ → ℕ} (hg : ∀ x ∈ S, g x ≤ Y^k) :
    (∑ x ∈ S, g x) ≤ Y^(1600 + k) := by
  rw [pow_add]
  calc
    _ ≤ ∑ _x ∈ S, Y^k := sum_le_sum hg
    _ = S.card * Y^k := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hS

theorem factorTotal {Y A B P Q : ℕ} (s : Scale Y A B P Q) (dvlim : ∀ n : ℕ, 0 < n → n ≤ Y^5000 → n.divisors.card ≤ Y) :
 (∑ t ∈ parSet A B, factor t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) ≤ Y^8003 := by
  have hy : 0 < Y := lt_of_lt_of_le (by decide) s.big
  let M := 4 * Y^1599
  have hM : M + M ≤ Y^1600 := by
    unfold M
    rw [← add_mul, pow_succ' Y 1599]
    exact Nat.mul_le_mul_right _ (le_trans (by decide) s.big)
  have hM' : M ≤ Y^1600 := (Nat.le_add_right _ _).trans hM
  have hAY : A ≤ Y^1599 := s.ah.trans (pow_le_pow_right₀ (show 1 ≤ Y from hy) (by decide))
  have ha : 4 * A ≤ M := Nat.mul_le_mul_left _ hAY
  have hb : 4 * B ≤ M := Nat.mul_le_mul_left _ s.bh
  have hA : (smallA A).card ≤ Y^1600 := by
    rw [smallA, Nat.card_Ioc]
    exact (Nat.sub_le _ _).trans (ha.trans hM')
  have hB : (pr B).card ≤ Y^1600 := by
    unfold pr
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Ioc]
    exact (Nat.sub_le _ _).trans (hb.trans hM')
  have boundA : ∀ x ∈ smallA A, x ≤ M :=
    fun _ hx => (mem_Ioc.mp hx).2.trans ha
  have boundB : ∀ x ∈ pr B, x ≤ M :=
    fun _ hx => (mem_Ioc.mp (mem_filter.mp hx).1).2.trans hb
  simp only [parSet, sum_product, factor]
  refine sumPow 6403 hB fun _ _ => ?_
  rw [sum_comm]
  refine sumPow 4803 hA fun e he => ?_
  have he0 : 0 < e := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp he).1
  have heM := boundA e he
  have hd : e.divisors.card ≤ Y :=
    dvlim e he0 (heM.trans (hM'.trans (Nat.pow_le_pow_right hy (by decide))))
  have bound {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ M) (h : ℕ) :
      (∑ x ∈ S, (Nat.dist h x).gcd e) ≤ Y^1601 := by
    rw [pow_succ' Y 1600]
    exact (gcdSum hS he0 h).trans (Nat.mul_le_mul hd
      ((Nat.add_le_add_left heM M).trans hM))
  simp only [← mul_sum]
  refine le_trans ?_ (Nat.pow_le_pow_right hy (by decide : 1601 + 3201 ≤ 4803))
  rw [← sum_mul, pow_add]
  apply Nat.mul_le_mul
  · simpa only [Nat.dist_zero_left] using bound boundA 0
  · rw [sum_comm]
    exact sumPow 1601 hB fun h _ => bound boundB h

end Mx

