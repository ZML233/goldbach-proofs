import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Formulas
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Primitive

/- SPDX-License-Identifier: Apache-2.0
Simulation of both stacks. No well-formedness assumption is needed on the
input program. Empty pops and reads use the frozen evaluator's own defaults.
-/

namespace RealExpDecision

open OMA.TarskiH3 FirstOrder FirstOrder.Language

section
variable {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} {x : α} {y : β}

private theorem rel_head (h : List.Forall₂ R xs ys) (d : R x y) :
    R (xs.headD x) (ys.headD y) := by
  cases h with
  | nil => exact d
  | cons h _ => exact h

private theorem rel_tail (h : List.Forall₂ R xs ys) :
    List.Forall₂ R xs.tail ys.tail := by
  cases h with
  | nil => exact .nil
  | cons _ h => exact h

private theorem rel_drop (h : List.Forall₂ R xs ys) :
    List.Forall₂ R (xs.drop 2) (ys.drop 2) := by
  cases h with
  | nil => exact .nil
  | cons _ h => simpa only [List.drop_succ_cons, List.drop_one] using rel_tail h

end

def GoodStacks (s : Stacks) (t : State) : Prop :=
  List.Forall₂ GoodT s.1 t.1 ∧ List.Forall₂ GoodP s.2 t.2

set_option maxHeartbeats 600000 in
theorem GoodStacks.step {s : Stacks} {t : State} (h : GoodStacks s t) (j : ℕ) :
    GoodStacks (front s j) (run t j) := by
  obtain ⟨ht, hp⟩ := h
  have ha := rel_head ht good_zero
  have hb := rel_head (rel_tail ht) good_zero
  have hc := rel_head hp good_false
  have hd := rel_head (rel_tail hp) good_false
  match j with
  | 0 => exact ⟨.cons good_zero ht, hp⟩
  | 1 => exact ⟨.cons good_one ht, hp⟩
  | 2 => exact ⟨.cons (ha.add hb) (rel_drop ht), hp⟩
  | 3 => exact ⟨.cons (ha.mul hb) (rel_drop ht), hp⟩
  | 4 => exact ⟨.cons ha.neg (rel_tail ht), hp⟩
  | 5 => exact ⟨.cons ha.exp (rel_tail ht), hp⟩
  | 6 => exact ⟨rel_drop ht, .cons (ha.le hb) hp⟩
  | 7 => exact ⟨ht, .cons hc.not (rel_tail hp)⟩
  | 8 => exact ⟨ht, .cons (hc.and hd) (rel_drop hp)⟩
  | k+9 =>
    have hn (j : ℕ) (hj : j < 9) : k+9 ≠ j := by omega
    simp only [front, hn 0 (by decide), hn 1 (by decide), hn 2 (by decide),
      hn 3 (by decide), hn 4 (by decide), hn 5 (by decide), hn 6 (by decide),
      hn 7 (by decide), hn 8 (by decide), ↓reduceIte, Nat.add_sub_cancel, run, Nat.even_iff]
    by_cases he : k % 2 = 0
    · simp only [he, ↓reduceIte]
      exact ⟨.cons (good_var _) ht, hp⟩
    · simp only [he, ↓reduceIte]
      exact ⟨ht, .cons (hc.all _) (rel_tail hp)⟩

theorem GoodStacks.fold {s : Stacks} {t : State} (h : GoodStacks s t) (l : List ℕ) :
    GoodStacks (l.foldl front s) (l.foldl run t) := by
  induction l generalizing s t with
  | nil => exact h
  | cons j l ih => exact ih (h.step j)

theorem compile_correct (l : List ℕ) :
    ∃ ψ : L.Sentence, Encodable.encode ψ = compileCode l ∧ (ℝ ⊨ ψ ↔ accepts l) := by
  have h0 : GoodStacks ([], []) ([], []) := ⟨.nil, .nil⟩
  have h : GoodP (pass l) ((l.foldl run ([], [])).2.headD (fun _ => False)) :=
    rel_head (h0.fold l).2 good_false
  obtain ⟨φ, hφ, hc, he⟩ := h []
  refine ⟨toBF φ hφ, ?_, ?_⟩
  · rw [toSent_encode_eq, compileCode, hc]
    rfl
  · rw [toSent_realize (fun _ => 0) (fun _ => 0), he, envRead_nil]
    rfl

theorem of_decidable (d : (L.completeTheory ℝ).IsDecidable) :
    ComputablePred accepts := by
  obtain ⟨f, hf, he⟩ := (Theory.isDecidable_completeTheory_iff ℝ).mp d
  refine ComputablePred.computable_iff.mpr
    ⟨_, hf.comp compile_prim.to_comp, funext fun l => propext ?_⟩
  obtain ⟨ψ, hc, hψ⟩ := compile_correct l
  rw [← hc, he, Language.mem_completeTheory]
  exact hψ.symm

end RealExpDecision
