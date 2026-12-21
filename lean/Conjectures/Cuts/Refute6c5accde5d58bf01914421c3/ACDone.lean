import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.ACTable18
import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.ACTable69
import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.ACTable120
import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.ACTable171
import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.ACTable222
import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.ACTable273

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
Checked rational parameters for each of the remaining lengths.
-/
namespace Neighbours.Sieve

lemma cards18_324 (m : ℕ) (hl : 18 ≤ m) (hu : m < 324) : covered m := by
  by_cases h18 : m < 69
  · exact cards18_69 m (by omega) h18
  by_cases h69 : m < 120
  · exact cards69_120 m (by omega) h69
  by_cases h120 : m < 171
  · exact cards120_171 m (by omega) h120
  by_cases h171 : m < 222
  · exact cards171_222 m (by omega) h171
  by_cases h222 : m < 273
  · exact cards222_273 m (by omega) h222
  exact cards273_324 m (by omega) hu

end Neighbours.Sieve
