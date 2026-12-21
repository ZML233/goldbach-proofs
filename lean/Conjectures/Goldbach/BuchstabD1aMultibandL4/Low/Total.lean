import Conjectures.Goldbach.BuchstabD1aMultibandL4.Low.Ranks
import Conjectures.Goldbach.BuchstabD1aMultibandL4.Low.Integral

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, BuchstabD1a1717GrhThreshold and
BuchstabD1aMultibandL1 at aad9fe7. Adapted from L2c (d48a8dcf) for a fifth marked band and its reward.
-/
section
namespace L4Occ.Pack.Dense
theorem total_fee :
    ∑ c ∈ patterns, fee (c.1-1) c.2 = ((List.range 9).map fun k => cost (k+2)).sum := by
  rw [patterns,List.sum_toFinset _ enumeration.2,entries,List.map_flatMap]
  generalize List.range 9 = l
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons,List.sum_append,ih,List.map_cons,List.sum_cons,List.map_map]
    rfl


theorem paid : (∑ c ∈ patterns, fee (c.1-1) c.2) = 12375706305 := by
  rw [total_fee]
  have hh (f : ℕ → ℕ) : ((List.range 9).map fun k => f (k+2)).sum = f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + 0)))))))) := by
    rw [show List.range 9 = [0,1,2,3,4,5,6,7,8] by rfl]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rw [hh]
  change cost 2 + (cost 3 + (cost 4 + (cost 5 + (cost 6 + (cost 7 + (cost 8 + (cost 9 + (cost 10 + 0)))))))) = _
  simp only [cert2,cert3,cert4,cert5,cert6,cert7,cert8,cert9,cert10]


end L4Occ.Pack.Dense

end
