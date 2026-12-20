import Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites.Defs

namespace Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites

theorem branch04_q4_lt_n {X n p m q : ℕ} (w : RawPairWitness X n p m q) :
    q ^ 4 < n :=
  Nat.lt_trans w.hq4X w.hXn

end Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites
