import Conjectures.TwinPrimes.OddtwinBoxMinimumAbove.Weights
import Conjectures.TwinPrimes.OddtwinBoxMinimumAbove.Single

namespace Above
open Finset
open scoped Classical

lemma decompose {F : Type} [Field F] [Fintype F] {p : ℕ} [CharP F p] (hp : 3 ≤ p)
    {n : ℕ} (hn : 100 ≤ n) (m : Multiset ℕ) (hs : m.sum = n)
    {Y : Polynomial F} (hYm : Y.Monic) (hYd : Y.natDegree = n) (hYsq : Squarefree Y) :
    letI : OddCarrier.Data p := DswLeastPrime.mkOddData3 F p hp
    test n m (TubeSieve.shape Y) =
      16 * ∑ t ∈ marks n, f n t m * DswLeastPrime.Z_real ((t : ℝ) / n) ((t : ℝ) / n) n Y := by
  letI : OddCarrier.Data p := DswLeastPrime.mkOddData3 F p hp
  by_cases hlarge : ∀ j ∈ m, (3099 / 10000 : ℝ) * n < (j : ℝ)
  · simp only [test, f, ite_eq_left hlarge, zero_mul, sum_const_zero, mul_zero]
  rw [test, ite_eq_right hlarge, split_marks hn m (TubeSieve.shape Y), sum_mul, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [f, ite_eq_right hlarge]
  by_cases hcut : t < least m ∧ n ≤ (least m - t) ^ 2
  · have hcard := small_card (by omega) ht m hs hcut.1
    have hkeep : m.card ≤ 4 ∧ t < least m ∧ n ≤ (least m - t) ^ 2 := ⟨hcard, hcut⟩
    rw [ite_eq_left hcut, ite_eq_left hkeep, single_eq hp hn ht hYm hYd hYsq]
    ring
  · have hskip : ¬ (m.card ≤ 4 ∧ t < least m ∧ n ≤ (least m - t) ^ 2) :=
      fun h => hcut h.2
    simp only [ite_eq_right hcut, ite_eq_right hskip, zero_mul, mul_zero]

end Above
