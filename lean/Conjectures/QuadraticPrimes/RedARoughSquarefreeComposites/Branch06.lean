import Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites.Defs

namespace Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites

theorem branch06_n_lt_p {X n p m q : ℕ} (w : RawPairWitness X n p m q) :
    n < p := by
  by_contra hnp
  have hle : p ≤ n := Nat.le_of_not_lt hnp
  have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le X) w.hXn
  have h1 : p ^ 1000 ≤ n ^ 1000 := Nat.pow_le_pow_left hle 1000
  have h2 : n ^ 1000 ≤ n ^ 1323 := Nat.pow_le_pow_right hn0 (by decide : 1000 ≤ 1323)
  exact Nat.not_le_of_gt w.hlarge (Nat.le_trans h1 h2)

end Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites
