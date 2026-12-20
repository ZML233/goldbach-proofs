import Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites.Defs
import Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites.Branch05
import Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites.Branch06

namespace Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites

theorem branch07_p_ne_q {X n p m q : ℕ} (w : RawPairWitness X n p m q) :
    p ≠ q :=
  Nat.ne_of_gt (Nat.lt_trans (branch05_q_lt_n w) (branch06_n_lt_p w))

end Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites
