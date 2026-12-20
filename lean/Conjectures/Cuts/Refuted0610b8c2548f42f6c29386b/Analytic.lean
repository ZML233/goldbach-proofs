import Conjectures.Cuts.Refuted0610b8c2548f42f6c29386b.Midpoints
import Conjectures.Cuts.Refuted0610b8c2548f42f6c29386b.Counting
import Conjectures.Cuts.Refuted0610b8c2548f42f6c29386b.Blocks
import Conjectures.Goldbach.GrhProgressionError

namespace PrimePair
theorem analytic (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) : AP := by
  have hh := MidpointCounting.of_block_measure MidpointSieve.blockK
    (MidpointSieve.exists_uniform_block_measure (Conjectures.Goldbach.GrhProgressionError hGRH))
  unfold AP admiss
  convert hh using 0
  congr!
end PrimePair
