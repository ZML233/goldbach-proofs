import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.WindowsBase

namespace Drift.Small

open Finset

/-- A window that admits arbitrary local exclusions at the small primes. -/
def Supply (t : ℕ) : Prop :=
  ∀ (y r : ℕ), t^100 < y → y ≤ 2^(400*t^2) → r.Coprime 105 →
    Windows.AP y (2^(t^2)) (2^(t^2/16)) (2^(t^2-t^2/8)) →
    ∀ (B : ℕ → Finset ℕ), (∀ q : ℕ, q.Prime → 11 ≤ q → q ≤ t^100 → (B q).card ≤ 8) →
      2^(t^2) ≤ t^6 * ((Ioc y (y+2^(t^2))).filter (fun p =>
        p.Prime ∧ p % 105 = r % 105 ∧
        ∀ q ∈ (Icc 11 (t^100)).filter Nat.Prime, p % q ∉ B q)).card

end Drift.Small
