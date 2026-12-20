import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxCorr

noncomputable section
open Finset Filter
open scoped Classical
namespace Mx

private theorem odd_multiples_card (A : ℕ) {d : ℕ} (hd : 0 < d) (ho : Odd d) :
    A / d ≤ ((aa A).filter fun a => d ∣ a).card := by
  let n := A / d
  calc
    A / d = (Ico n (2 * n)).card := by
      rw [Nat.card_Ico]
      change n = 2 * n - n
      omega
    _ ≤ _ := by
      apply card_le_card_of_injOn (fun i => d * (2 * i + 1))
      · intro i hi
        obtain ⟨hil, hiu⟩ := mem_Ico.mp hi
        change d * (2 * i + 1) ∈ (aa A).filter (fun a => d ∣ a)
        rw [mem_filter, aa, mem_filter, mem_Ioc]
        refine ⟨⟨⟨?_, ?_⟩, ho.mul ⟨i, rfl⟩⟩, dvd_mul_right _ _⟩
        · calc
            A < d * (n + 1) := Nat.lt_mul_div_succ A hd
            _ ≤ d * (2 * i + 1) := Nat.mul_le_mul_left _ (by omega)
        · calc
            d * (2 * i + 1) ≤ d * (4 * n) := Nat.mul_le_mul_left _ (by omega)
            _ = 4 * (d * n) := Nat.mul_left_comm _ _ _
            _ ≤ 4 * A := Nat.mul_le_mul_left _ (Nat.mul_div_le A d)
      · intro i _ j _ hij
        have h : 2 * i + 1 = 2 * j + 1 := Nat.eq_of_mul_eq_mul_left hd hij
        omega

private theorem odd_of_interval {Y M d : ℕ} (hy : 10 ≤ Y) (hm : Y ≤ M)
    (hl : 9 * M / 20 < d) (hd : d.Prime) : Odd d :=
  hd.odd_of_ne_two (by omega)

private theorem diag_term {n a d : ℕ} (hd : d.Prime) (hn : d^16 ≤ n) :
    atom d a * term n a d ≤ if d ∣ a then -(1 / 2 : ℝ) else 0 := by
  by_cases ha : d ∣ a
  · have h₂ : (2 : ℝ) ≤ d := by exact_mod_cast hd.two_le
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h₂
    simp only [atom, term, mob, ha, hn, and_self, ite_true,
      ArithmeticFunction.moebius_apply_prime hd, Int.cast_neg, Int.cast_one]
    linarith only [h]
  · simp [atom, term, ha]

theorem diag {Y A B P Q : ℕ} (s : Scale Y A B P Q) {b p q : ℕ} (hb : b ∈ pr B)
    (hp : p ∈ pr P) (hq : q ∈ pr Q) {d : ℕ} (hd : d ∈ primesD Y) :
    tr A b p q d d ≤ -(A:ℝ) / (4*Y^300) := by
  obtain ⟨hdI, hprime⟩ := mem_filter.mp hd
  obtain ⟨hdl, hdu⟩ := mem_Ioc.mp hdI
  have hy : 10 ≤ Y := le_trans (by decide : 10 ≤ 10^10) s.big
  have hy₀ : 0 < Y := by omega
  have hy₃ : Y ≤ Y^300 := le_self_pow₀ hy₀ (by decide)
  have ho := odd_of_interval hy hy₃ hdl hprime
  have hdA : d ≤ A :=
    hdu.trans ((pow_le_pow_right₀ hy₀ (by decide : 300 ≤ 1596)).trans s.al)
  have hpow : d^16 ≤ A * P := by
    rw [s.ap]
    calc
      d^16 ≤ (Y^300)^16 := pow_le_pow_left₀ (Nat.zero_le d) hdu _
      _ = Y^4800 := by rw [← pow_mul, show (300 : ℕ) * 16 = 4800 by decide]
  let S := (aa A).filter fun a => d ∣ a
  have hcard : A / d ≤ S.card := odd_multiples_card A hprime.pos ho
  have hdiv := Nat.div_pos hdA hprime.pos
  have hsize : A ≤ 2 * Y^300 * S.card := by
    calc
      A ≤ d * (A / d + 1) := (Nat.lt_mul_div_succ A hprime.pos).le
      _ ≤ Y^300 * (2 * S.card) := by
        rw [two_mul]
        exact Nat.mul_le_mul hdu (Nat.add_le_add hcard (Nat.le_trans hdiv hcard))
      _ = 2 * Y^300 * S.card := by rw [Nat.mul_left_comm, Nat.mul_assoc]
  have hsizeR : (A : ℝ) ≤ 2 * (Y : ℝ)^300 * S.card := by exact_mod_cast hsize
  calc
    tr A b p q d d ≤ ∑ a ∈ aa A, if d ∣ a then -(1 / 2 : ℝ) else 0 := by
      apply sum_le_sum
      intro a ha
      have ha' := (mem_Ioc.mp (mem_filter.mp ha).1).1.le
      have hp' := (mem_Ioc.mp (mem_filter.mp hp).1).1.le
      have hb' := (mem_Ioc.mp (mem_filter.mp hb).1).1.le
      have hq' := (mem_Ioc.mp (mem_filter.mp hq).1).1.le
      apply diag_term hprime
      exact (Nat.le_add_right_of_le hpow).trans
        (Nat.add_le_add (Nat.mul_le_mul ha' hp') (Nat.mul_le_mul hb' hq'))
    _ = (S.card : ℝ) * -(1 / 2 : ℝ) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ -(A:ℝ) / (4*Y^300) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [hsizeR]

end Mx
