import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.SmallBase
import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.MiddleBase
import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.FinishBase

namespace Drift
open Finset

def GoodWindow (t a : ℕ) : Prop :=
  let W := 2^(t^2)
  let M := 2^(256*t^2)
  t^100 < a ∧ M/2 ≤ a ∧ a+W ≤ M^2 ∧ a ≤ 2^(400*t^2) ∧
    Windows.AP a W (2^(t^2/16)) (2^(t^2-t^2/8))

def Source (y : ℕ) : Prop := y % 2 = 1 ∧ y.Coprime 105

def Safe (t : ℕ) (v : ℕ → ℕ) (y : ℕ) : Prop :=
  Source y ∧ ∀ q : ℕ, q.Prime → q ≤ 2^(t^2)*t^10 → ¬ q ∣ v q + y

def Eligible (t : ℕ) : Prop :=
  let W := 2^(t^2)
  ∀ (S : Finset ℕ) (a : ℕ → ℕ), S.card ≤ W*t^5 →
    (∀ y ∈ S, Source y) →
    (∀ y ∈ S, GoodWindow t (a y) ∧ a y + W + 20 ≤ y) →
    ∃ (v : ℕ → ℕ) (C : ℕ → Finset ℕ),
      (∀ q : ℕ, q ≤ 7 → v q = 0) ∧
      ∀ y ∈ S, W / t^40 ≤ (C y).card ∧ (C y).card ≤ W ∧
        ∀ p ∈ C y, p ∈ Ioc (a y) (a y + W) ∧ p.Prime ∧
          p % 105 = Local.residue y ∧ ∀ z ∈ Out y p, Safe t v z

end Drift
