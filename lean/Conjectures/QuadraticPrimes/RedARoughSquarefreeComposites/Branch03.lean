import Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites.Defs

namespace Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites

theorem branch03_q_dvd {X n p m q : ℕ} (w : RawPairWitness X n p m q) :
    q ∣ n ^ 2 + 1 :=
  dvd_trans w.hqm ⟨p, by rw [w.heq, Nat.mul_comm]⟩

end Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites
