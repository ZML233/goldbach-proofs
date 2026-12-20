import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Digits.Lemmas

theorem Conjectures.Goldbach.AnfwRadixOddBaseDigitsumParityAndExceptions : (by
  classical
  exact
    (∀ k a : ℕ, (Nat.digits (2 * k + 3) a).sum % 2 = a % 2) ∧
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧
      ((Nat.digits 7 p).sum).Prime ∧ ((Nat.digits 7 q).sum).Prime ∧ p + q = 12) ∧
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧
      ((Nat.digits 11 p).sum).Prime ∧ ((Nat.digits 11 q).sum).Prime ∧ p + q = 32)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k a
    exact (Nat.modEq_digits_sum 2 (2 * k + 3) (by omega) a).symm
  · rintro ⟨p, q, hp, hq, hlp, hlq, hdp, hdq, hs⟩
    have test : ∀ i : Fin 10, 3 ≤ i.val → i.val.Prime → (12 - i.val).Prime →
        (Nat.digits 7 i.val).sum.Prime → ¬ (Nat.digits 7 (12 - i.val)).sum.Prime := by decide
    have he : 12 - p = q := by omega
    apply test ⟨p, by omega⟩ hlp hp _ hdp
    · change (Nat.digits 7 (12 - p)).sum.Prime
      rwa [he]
    · change (12 - p).Prime
      rwa [he]
  · rintro ⟨p, q, hp, hq, hlp, hlq, hdp, hdq, hs⟩
    have test : ∀ i : Fin 30, 3 ≤ i.val → i.val.Prime → (32 - i.val).Prime →
        (Nat.digits 11 i.val).sum.Prime → ¬ (Nat.digits 11 (32 - i.val)).sum.Prime := by decide
    have he : 32 - p = q := by omega
    apply test ⟨p, by omega⟩ hlp hp _ hdp
    · change (Nat.digits 11 (32 - p)).sum.Prime
      rwa [he]
    · change (32 - p).Prime
      rwa [he]
