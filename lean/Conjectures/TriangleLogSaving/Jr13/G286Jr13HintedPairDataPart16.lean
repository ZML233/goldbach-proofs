import Conjectures.TriangleLogSaving.Jr13.G286Jr13HintedPairDataPart15

namespace JR13
open Finset

theorem hintedPairChecksrr (x : ℕ) (hl : 105 ≤ x) (hh : x < 140) :
    checkHintedPairs x = true := by
  by_cases cut : x < 122
  ·
    exact hintedPairChecksrrl x hl cut
  ·
    exact hintedPairChecksrrr x (by omega) hh

theorem hintedPairChecksr (x : ℕ) (hl : 70 ≤ x) (hh : x < 140) :
    checkHintedPairs x = true := by
  by_cases cut : x < 105
  ·
    exact hintedPairChecksrl x hl cut
  ·
    exact hintedPairChecksrr x (by omega) hh

theorem hintedPairChecks (x : ℕ) (hl : 0 ≤ x) (hh : x < 140) :
    checkHintedPairs x = true := by
  by_cases cut : x < 70
  ·
    exact hintedPairChecksl x hl cut
  ·
    exact hintedPairChecksr x (by omega) hh

theorem certifiedHintedPairs :
    ∀ p : Fin 140, ∀ x ∈ R p.val, ∀ y ∈ R p.val, x < y → ∀ e, PairCert x y e :=
  fun p _ hx _ hy hxy => hinted_pair_pass (hintedPairChecks p.val (Nat.zero_le _) p.isLt) hx hy hxy

end JR13
