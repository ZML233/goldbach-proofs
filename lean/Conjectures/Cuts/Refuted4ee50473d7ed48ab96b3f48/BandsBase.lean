import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.EligibleBase
import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.GhostBase

namespace Drift
open Finset

def Land (S : Finset ℕ) (level : ℕ → ℕ) (L i : ℕ) (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, i < L → x ∈ S ∧ level x = i

def Bands (t : ℕ) : Prop :=
  let W := 2^(t^2)
  let M := 2^(256*t^2)
  let L := 64*t^2
  ∃ (S : Finset ℕ) (level a : ℕ → ℕ),
    (∃ s ∈ S, level s = 1) ∧
    S.card ≤ W*t^5 ∧
    (∃ B : Finset ℕ, B.card ≤ t^5 ∧ ∀ y ∈ S, ∃ b ∈ B, b ≤ y ∧ y ≤ b+100*W) ∧
    (∀ y ∈ S, Source y ∧ y ≤ M^2 ∧ level y < L) ∧
    (∀ y ∈ S, GoodWindow t (a y) ∧ a y + W + 20 ≤ y) ∧
    (∀ y ∈ S, ∀ p ∈ Ioc (a y) (a y + W), p.Prime → p % 105 = Local.residue y →
      (if level y = 0 then
        Land S level L 1 (R y p) ∧ Land S level L 1 (Lft y p)
      else
        (Land S level L (level y + 1) (R y p) ∧ Land S level L 0 (Lft y p)) ∨
        (Land S level L (level y + 1) (Lft y p) ∧ Land S level L 0 (R y p))))

end Drift
