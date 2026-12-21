import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.Comparison
import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.FixedPoints
import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.ShortLists
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-
Adapted from the proof by Matija Bucić, BabaiDiameter/Conclusion.lean.
https://github.com/mbucic4/polynomial-diameter-palomar/tree/9834e442632fb44b1041533d8567e115e70bf31a
Apache License 2.0, distributed in the repository LICENSE.
https://www.apache.org/licenses/LICENSE-2.0
Mathematics by Matija Bucić, Fankang He and Filip Kučerák,
https://hexagonmath.org/2612.04299v2 (CC BY 4.0).

Modified for this contribution. Ported to Mathlib 4.36, with reorganized
modules, revised declarations and proofs, and condensed documentation.
-/
namespace BabaiDiameter

namespace PolyDiam

set_option maxRecDepth 24576 in
theorem polynomial_diameter :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      (∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤ (n:ℝ)^C) ∧
      (∀ S : Set (Equiv.Perm (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤ (n:ℝ)^C) := by
  obtain ⟨_,h⟩ := ManyStep.verified
  exact reduction h Short.product_step Switch.verified

set_option maxRecDepth 24576 in
theorem theorem_one :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      ∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤ (n:ℝ)^C := by
  obtain ⟨C,hC,h⟩ := polynomial_diameter
  exact ⟨C,hC,fun n hn => (h n hn).1⟩

end PolyDiam
end BabaiDiameter
