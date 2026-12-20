import Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites.Defs

namespace Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites

theorem branch02_p_dvd {X n p m q : ℕ} (w : RawPairWitness X n p m q) :
    p ∣ n ^ 2 + 1 :=
  ⟨m, w.heq⟩

end Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites
