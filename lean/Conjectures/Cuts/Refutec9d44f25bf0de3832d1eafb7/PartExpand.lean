import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxCorr

noncomputable section
open Finset Filter
open scoped Classical
namespace Mx

private theorem total_bound_for_cost {Y A B P Q : ℕ} (s : Scale Y A B P Q)
    {a b p q : ℕ} (ha : a ≤ 4*A) (hb : b ≤ 4*B) (hp : p ≤ 4*P) (hq : q ≤ 4*Q) :
    a*p + b*q ≤ (2 * Y^300)^16 := by
  calc
    a*p + b*q ≤ 4*A*(4*P) + 4*B*(4*Q) :=
      Nat.add_le_add (Nat.mul_le_mul ha hp) (Nat.mul_le_mul hb hq)
    _ = 16*(A*P) + 16*(B*Q) := by ring
    _ = 32 * Y^4800 := by rw [s.ap, s.bq, ← add_mul]
    _ ≤ 2^16 * Y^4800 := Nat.mul_le_mul_right _ (by decide)
    _ = (2 * Y^300)^16 := by rw [mul_pow, ← pow_mul]

private theorem cost_sum_kg {Y n a : ℕ} (ha : 0 < a) (hn : n ≤ (2 * Y^300)^16) :
    cost n a = -(∑ k ∈ kg Y, term n a k) := by
  have hs : (Icc 1 a).filter (fun k => k ∣ a ∧ k^16 ≤ n) =
      (kg Y).filter (fun k => k ∣ a ∧ k^16 ≤ n) := by
    ext k
    simp only [kg, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hk, _⟩, hd, hpow⟩
      have hle : k ≤ 2 * Y^300 := by
        by_contra! h
        exact (Nat.not_lt_of_ge (hpow.trans hn)) (Nat.pow_lt_pow_left h (by decide))
      exact ⟨⟨hk, hle⟩, hd, hpow⟩
    · rintro ⟨⟨hk, _⟩, hd, hpow⟩
      exact ⟨⟨hk, Nat.le_of_dvd ha hd⟩, hd, hpow⟩
  unfold cost
  rw [hs, sum_filter]
  rfl

private theorem cost_prime_large {Y n b : ℕ} (hb : b.Prime) (hlarge : 2 * Y^300 < b)
    (hn : 1 ≤ n) (hmax : n ≤ (2 * Y^300)^16) : cost n b = -1 := by
  have h1 : 1 ∈ kg Y := by
    refine mem_Icc.mpr ⟨le_rfl, ?_⟩
    by_contra! h
    exact (Nat.not_lt_of_ge (hn.trans hmax)) (by simpa using
      (Nat.pow_lt_pow_left h (show 16 ≠ 0 by decide)))
  rw [cost_sum_kg hb.pos hmax, sum_eq_single_of_mem 1 h1]
  · simp [term, mob, hn]
  · intro k hk hne
    apply ite_eq_right
    rintro ⟨hd, _⟩
    have heq := (hb.eq_one_or_self_of_dvd k hd).resolve_left hne
    exact (lt_of_le_of_lt (mem_Icc.mp hk).2 hlarge).ne heq

private theorem cutoff_le_pow {Y m n r : ℕ} (hY : 2 ≤ Y) (hm : m ≠ 0)
    (hr : r = m + n) : 2 * Y^n ≤ Y^r := by
  rw [hr, pow_add]
  exact Nat.mul_le_mul_right _ (hY.trans (Nat.le_self_pow hm Y))

theorem expandCore {Y A B P Q : ℕ} (s : Scale Y A B P Q) {b p q : ℕ}
    (hb : b ∈ pr B) (hp : p ∈ pr P) (hq : q ∈ pr Q) :
    core Y A b p q = ∑ d ∈ primesD Y, ∑ k ∈ kg Y, tr A b p q d k := by
  obtain ⟨hbI, hbprime⟩ := mem_filter.mp hb
  obtain ⟨hpI, _⟩ := mem_filter.mp hp
  obtain ⟨hqI, hqprime⟩ := mem_filter.mp hq
  have hY : 2 ≤ Y := le_trans (by decide : 2 ≤ 10^10) s.big
  have hlarge : 2 * Y^300 < b := by
    refine lt_of_le_of_lt (le_trans ?_ s.bl) (mem_Ioc.mp hbI).1
    exact cutoff_le_pow (m := 1298) hY (by decide) (by decide)
  unfold core tr
  conv_rhs =>
    arg 2
    ext d
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl ?_
  intro a ha
  obtain ⟨hal, hah⟩ := mem_Ioc.mp (mem_filter.mp ha).1
  have hmax := total_bound_for_cost s hah (mem_Ioc.mp hbI).2 (mem_Ioc.mp hpI).2
    (mem_Ioc.mp hqI).2
  have hn : 1 ≤ a*p + b*q := le_trans (Nat.mul_pos hbprime.pos hqprime.pos)
    (Nat.le_add_left _ _)
  change x Y a * (cost (a*p + b*q) a * cost (a*p + b*q) b) = _
  rw [cost_prime_large hbprime hlarge hn hmax, cost_sum_kg (Nat.zero_lt_of_lt hal) hmax,
    mul_neg_one, neg_neg]
  rw [x, sum_mul]
  simp only [mul_sum]

end Mx
