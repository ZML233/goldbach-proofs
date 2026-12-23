import Mathlib
import Conjectures.CenterManuscripts.CriticalDistanceSharp.Base
import Conjectures.CenterManuscripts.CriticalDistanceSharp.Book
import Conjectures.CenterManuscripts.CriticalDistanceSharp.CompactFit
import Conjectures.CenterManuscripts.CriticalDistanceSharp.CycleFit
import Conjectures.CenterManuscripts.CriticalDistanceSharp.Lower
import Conjectures.CenterManuscripts.CriticalDistanceSharp.Perturb
import Conjectures.CenterManuscripts.CriticalDistanceSharp.SharpMain
import Conjectures.CenterManuscripts.CriticalDistanceSharp.ShiftFit
import Conjectures.CenterManuscripts.CriticalDistanceSharp.SmoothFit
import Conjectures.CenterManuscripts.CriticalDistanceSharp.UpCount
import Conjectures.CenterManuscripts.CriticalDistanceSharp.UpFloor
import Conjectures.CenterManuscripts.CriticalDistanceSharp.UpInd
import Conjectures.CenterManuscripts.CriticalDistanceSharp.Upper

import Mathlib

theorem Conjectures.CenterManuscripts.CriticalDistanceSharp : (by
  classical
  exact let fit := fun {V : Type} (G : SimpleGraph V) (d : ℝ) => ∃ x : V → ℝ, Function.Injective x ∧ ∀ u v, G.Adj u v → 1 ≤ |x u - x v| ∧ |x u - x v| ≤ d; ∀ p q : ℕ, 0 < q → 2*q < p → p.Coprime q → let d := (p:ℝ)/q-1; IsLeast {n : ℕ | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), Fintype.card V = n ∧ (∀ e : ℝ, d < e → fit G e) ∧ ¬ fit G d} (p+2)) := by
  simpa only [EES.Fails, EES.Fits] using fun p q hq hp hc => EES.sharp p q hq hp hc
