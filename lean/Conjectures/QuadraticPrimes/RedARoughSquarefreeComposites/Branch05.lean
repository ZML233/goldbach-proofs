import Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites.Defs

namespace Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites

theorem branch05_q_lt_n {X n p m q : ℕ} (w : RawPairWitness X n p m q) :
    q < n :=
  Nat.lt_of_le_of_lt (Nat.le_self_pow (by decide : 4 ≠ 0) q) (Nat.lt_trans w.hq4X w.hXn)

end Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites
