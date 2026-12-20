import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Conclusion
import Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites.Defs

namespace Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites

theorem branch01_raw_pair : RawPair1323 := by
  obtain ⟨X₀, hX₀, hmain⟩ :=
    Conjectures.QuadraticPrimes.MarkedCofactor.Shared.common_pair
      Conjectures.QuadraticPrimes.MarkedCofactor.Profile.Lift.Rosser.Scope.Desk.Engine.Packed.Island.simultaneous
  refine ⟨X₀, hX₀, fun X hX => ?_⟩
  obtain ⟨n, p, m, q, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hmain X hX
  exact ⟨n, p, m, q, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩⟩

end Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites
