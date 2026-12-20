import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.AxBridge
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.RankFinite
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.RankReal
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.ZeroSlots

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- RealReflection.lean
section
namespace TarskiDC
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiExponentialFunctionProblem

theorem Level.finite_bound : Level.FiniteBound :=
  Level.finite_of_one Level.closed_rank_one

theorem Reg.real_regular_finite : Reg.RegularFinite :=
  Rank.regular_finite Level.finite_bound

theorem no_escape : NoEscape := Rank.no_escape Level.finite_bound

theorem real_reflection : FromReal dcTheory ℝ := from_real no_escape

theorem decidable_of_true_back (sc : RealSchanuelConjecture) (h : TrueBack dcTheory ℝ) :
    (Language.orderedExpField.completeTheory ℝ).IsDecidable :=
  of_two_pass sc no_escape h

theorem decidable_of_regular_range (sc : RealSchanuelConjecture) (h : Reg.RegularRange) :
    (Language.orderedExpField.completeTheory ℝ).IsDecidable :=
  decidable_of_true_back sc (Reg.regular_true_back h)

end TarskiDC
end

-- SlotInduction.lean
section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiExponentialFunctionProblem

def BoundsStep : Prop := ∀ {l : ℕ}, 0 < l → Below l → BoundedAt l
def DescentStep : Prop := ∀ {l : ℕ}, 0 < l → Below l → BoundedAt l → Below (l+1)

theorem below_all (hb : BoundsStep) (hd : DescentStep) (l : ℕ) : Below (l+1) := by
  induction l with
  | zero => exact below_one
  | succ l ih =>
    have hl : 0 < l + 1 := Nat.succ_pos l
    apply @hd (l+1) hl
    · exact ih
    · apply @hb (l+1) hl
      exact ih

theorem range_of_steps (hb : BoundsStep) (hd : DescentStep) : RegularRange := by
  intro M K _ _ _ _ _ _ _ _ a b hm hn f hf he n x hx
  let s : Fin n → Bool := fun _ => true
  apply below_all hb hd (slots s) (f := f) ⟨a,b,hm,hn,hf,he⟩ s (Nat.lt_succ_self _) x
  obtain ⟨P,hz,hr⟩ := hx
  exact ⟨P,fun i => clean_all (P i),hz,hr⟩

theorem true_back_of_steps (hb : BoundsStep) (hd : DescentStep) : TrueBack dcTheory ℝ :=
  regular_true_back (range_of_steps hb hd)

theorem decide_of_steps (sc : RealSchanuelConjecture) (hb : BoundsStep) (hd : DescentStep) :
    (Language.orderedExpField.completeTheory ℝ).IsDecidable :=
  TarskiDC.decidable_of_true_back sc (true_back_of_steps hb hd)

end TarskiDC.Reg.Signed
end
