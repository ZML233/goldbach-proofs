import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Mist_Rule

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/RankCircuits/Mist/Lift.lean
   Original module: OAI.NumberTheory.RankCircuits.Mist.Lift -/
/-! DiscreteLift comparisons to ℝ. -/
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Mist

structure DiscreteLift (α : Type) [LinearOrder α] where
  f : α → ℝ
  mono : StrictMono f

def liftN : DiscreteLift ℕ := ⟨fun x => (x:ℝ), fun _ _ => Nat.cast_lt.mpr⟩
def liftZ : DiscreteLift ℤ := ⟨fun x => (x:ℝ), fun _ _ => Int.cast_lt.mpr⟩

namespace DiscreteLift

variable {α : Type} [LinearOrder α] (l : DiscreteLift α) (x y : α)

lemma le : (x ≤ y) ↔ l.f x ≤ l.f y := l.mono.le_iff_le.symm
lemma lt : (x < y) ↔ l.f x < l.f y := l.mono.lt_iff_lt.symm
lemma eq : (x = y) ↔ l.f x = l.f y := l.mono.injective.eq_iff.symm

end DiscreteLift
end OAI.NumberTheory.RankCircuits.Mist
